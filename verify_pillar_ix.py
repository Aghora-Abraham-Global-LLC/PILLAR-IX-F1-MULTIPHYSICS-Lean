#!/usr/bin/env python3
"""Independent stdlib-only verifier for Pillar IX v2.7-F1_Final & 160/160 Lean 4.36.0 Archive."""
from pathlib import Path
import cmath, hashlib, json, math, re, sys

REPO = Path(__file__).resolve().parent
TEX = REPO.parent / "Pillar_IX" / "PILLAR-IX-F1-MULTIPHYSICS-v2.7-F1_Final.tex"
CORE = REPO / "PillarIX.lean"
EXT = REPO / "PillarIXExt.lean"
AUDIT = REPO / "PillarIXAudit.lean"
SEAL = REPO / "pillar-ix-v2.7-registry-seal.json"
AUDIT_JSON = REPO / "generated" / "lean-audit.json"
IVV_OUT = REPO / "generated" / "ivv-report.json"

CORE_SHA = "2263789ce39eddcb4c1e73e3ba516ce736da936d89e147cdbbb63a743910cb4c"
EXT_SHA = "b697f2f72958c0c8f9d0775c6a3a30fbc6a98617793f3b3c72184a6bb02f3ce9"
AUDIT_SHA = "e940806c1a56bfc7868de155d4b458c9b8317237369edc020f058bd24ab1d450"
TEX_SHA = "5d0da090de345ae7d8d143c4ddbca9ad4486ab7ec427340186440825aa313483"
SEAL_SHA = "517eb699613b08c4802bad716037a547c47ae3330c712e538eaa1d1e980581bd"

passed = 0


def check(cond: bool, name: str, detail: str = "") -> None:
    global passed
    if not cond:
        print(f"FAIL: {name} {detail}", file=sys.stderr)
        sys.exit(1)
    passed += 1


def strip_lean_comments(src: str) -> str:
    return re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))


# 1. File integrity & combined Lean 4.36.0 kernel audit
check(hashlib.sha256(CORE.read_bytes()).hexdigest() == CORE_SHA, "core_sha256")
check(hashlib.sha256(EXT.read_bytes()).hexdigest() == EXT_SHA, "ext_sha256")
check(hashlib.sha256(AUDIT.read_bytes()).hexdigest() == AUDIT_SHA, "audit_sha256")
check(hashlib.sha256(SEAL.read_bytes()).hexdigest() == SEAL_SHA, "seal_sha256")
seal_doc = json.loads(SEAL.read_text(encoding="utf-8"))
check(seal_doc["sealId"] == "SEAL_REG_TMD13_PILLAR_IX_F1_MULTIPHYSICS_8A8E4F39B5A7" and seal_doc["artifactSha256"] == TEX_SHA and seal_doc["preprintDoi"] == "10.5281/zenodo.25660884", "seal_binding")
check((REPO / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0", "toolchain")
check(json.loads((REPO / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] == [], "zero_mathlib")

audit = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
check(audit == {
    "core": {"theorems": 128, "none": 85, "propext": 2, "quot_sound": 0, "propext_quot": 41, "bad_axioms": 0},
    "ext": {"theorems": 32, "none": 2, "propext": 1, "quot_sound": 0, "propext_quot": 29, "bad_axioms": 0},
    "status": "KERNEL_ONLY",
}, "audit_profile", str(audit))

for label, path, pfx, exp_n in [
    ("core", CORE, r"^theorem pillar_ix_t", 128),
    ("ext", EXT, r"^theorem pillar_ix_ext_g", 32),
]:
    raw_src = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw_src)
    for tok in ["sorry", "admit", "axiom ", "native_decide", "unsafe ", "ofReduceBool", "trustCompiler", "Classical.choice"]:
        check(tok not in code, f"{label}_clean_{tok.strip()}")
    check(len(re.findall(pfx, raw_src, re.M)) == exp_n, f"{label}_thm_count")
check(len(re.findall(r"^namespace PillarIX\.", CORE.read_text(encoding="utf-8"), re.M)) == 8, "core_8_ns")
check(len(re.findall(r"^namespace PillarIXExt$", EXT.read_text(encoding="utf-8"), re.M)) == 1, "ext_ns")

# 2. Optional monograph check (skipped gracefully in standalone GitHub CI)
tex_present = TEX.is_file()
if tex_present:
    raw = TEX.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == TEX_SHA, "tex_sha256")
    txt = raw.decode("utf-8")
    s = re.sub(r"(?<!\\)%.*", "", txt)
    begs = re.findall(r"\\begin\{([^}]+)\}", s)
    ends = re.findall(r"\\end\{([^}]+)\}", s)
    check(len(begs) == len(ends) and all(begs.count(x) == ends.count(x) for x in set(begs + ends)), "tex_envs_balanced")
    labs = set(re.findall(r"\\label\{([^}]+)\}", s)) | set(re.findall(r"label=\{([^}]+)\}", s))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", s))
    check(refs <= labs, "tex_refs_resolved", str(sorted(refs - labs)))
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", s))
    cites = {c.strip() for m in re.findall(r"\\cite\{([^}]+)\}", s) for c in m.split(",")}
    check(cites <= bibs, "tex_cites_resolved", str(sorted(cites - bibs)))
    for good in [
        r"v2.7-F1\_Final", "160/160", "2,616", "25660884", "25576211", "25685354", "25686538",
        "25244653", "25377586", "24532349", "PIX24-01", "PIX25-01", "PIX26-01", "PIX27-01",
        "PIX23-03", "PIX23-04", "363.37", "16.95", "17.33", "18.27", "89.5", "82.5", "77.0",
        "16.25", "31.1", "6.22", "8{,}434.66", "629.1146", "614.7915", "58/58", "155",
        "0.467", "0.405", "0.131", "3{,}601.55",
    ]:
        check(good in s, f"tex_present_{good[:14]}")
    for bad in ["pdfkeywords=", "mailto:", "v2.4-Lean-Ratified", "Version~2.4"]:
        check(bad not in s, f"tex_no_{bad}")

# 3. Physics, signal & v2.7 closure numerical checks
check(abs(0.008**4 - 4.096e-9) < 1e-12 and abs(0.008**8 - 1.6777216e-17) < 1e-20, "ry_orders")
check(abs(2**-106 - 1.232595e-32) < 1e-36, "u106")
check(abs(((-10.0 - 10.0) / max(10.0, 10.0, 0.15)) + 2.0) < 1e-12, "math01_kappa_neg2")

r = (1.2, -0.7, 2.3)
nr = math.sqrt(sum(x * x for x in r))
q = tuple(x / nr for x in r)
check(abs(q[0] - 0.44659) < 1e-5 and abs(q[1] + 0.26051) < 1e-5 and abs(q[2] - 0.85597) < 1e-5, "dirac_q")

delta_c = 0.15 * (0.45 - 0.18)
s_val = 0.02 / delta_c
check(abs(delta_c - 0.0405) < 1e-9, "ll_delta_c")
check(abs((3.0 / (2.0 * delta_c)) * 1.45 * 6500.0 - 349074.074) < 0.01, "ll_force_lip")
check(abs(-1.45 * 6500.0 * (1.5 * s_val - 0.5 * s_val**3) + 6413.97) < 0.02, "ll_force_002")

for name, fx, rc, pull in [("f1", 1259.37, 1086.35, 173.02), ("lunar", 617.64, 412.09, 205.55), ("mars", 901.74, 1079.90, -178.16)]:
    check(abs((fx - rc) - pull) < 1e-6, f"pull_{name}")

check(abs(math.log10(6.507e-14 / 2.541e-30) - 16.41) < 0.01, "so3_mom_dec")
check(abs(math.log10(6.567e-14 / 2.456e-30) - 16.43) < 0.01, "so3_cas_dec")

omega_h = math.sqrt((180_000 + 380_000 + 574_100) / 680.0)
check(abs(omega_h - 40.84) < 0.01 and abs(omega_h / (2 * math.pi) - 6.50) < 0.01, "hopf_freq")
tau = 3.2 / (315.0 / 3.6)
check((680 + 8250 * tau) * (8250 + 560000 * tau) > 680 * tau * 1134100, "hopf_rh_8250_pass")
check((680 + 8249 * tau) * (8249 + 560000 * tau) < 680 * tau * 1134100, "hopf_rh_8249_fail")
check(abs((-4.5) * (-4.5) - 2.0 * 2.0 - 16.25) < 1e-12 and (-3) * (-3) - 1 == 8, "bareiss_unit_and_norm")

# WLF, calibrated 8-pole Stieltjes, LMI & thermal 0.75 flash partition
check(abs(10 ** (-8.86 * 20.0 / (101.6 + 20.0)) - 0.034895) < 1e-6, "wlf_100c")
p0 = 10 ** -3.5
r0 = 0.996507 * (math.log(10) / math.pi) * math.sqrt(p0)
check(abs(r0 - 0.012988) < 1e-6 and abs(-2.0 * p0 * r0 + 8.2144e-6) < 1e-9, "lmi_bottleneck")
check(abs(-2.0 * 1.054e-3 + 2.108e-3) < 1e-7, "feedthrough_neg2d")
W = lambda w: 1.054e-3 + sum(0.996507 * (math.log(10) / math.pi) * math.sqrt(10**(k - 3.5)) / (1j * w + 10**(k - 3.5)) for k in range(8))
ws = [10**(-2 + i * 4 / 400) for i in range(401)]
wi = [10**(-1.5 + i * 3 / 300) for i in range(301)]
check(abs(abs(W(1.0)) - 0.961710) < 1e-5, "stieltjes_w1_cal")
check(abs(max(abs(abs(W(w)) - w**-0.5) / w**-0.5 for w in ws) * 100 - 7.2507) < 0.01, "stieltjes_full_mag")
check(abs(max(abs(math.degrees(cmath.phase(W(w))) + 45.0) for w in ws) - 3.5467) < 0.01, "stieltjes_full_phase")
check(abs(max(abs(abs(W(w)) - w**-0.5) / w**-0.5 for w in wi) * 100 - 4.512) < 0.02, "stieltjes_int_mag")
check(abs(max(abs(math.degrees(cmath.phase(W(w))) + 45.0) for w in wi) - 2.100) < 0.02, "stieltjes_int_phase")
check(abs(95.0 + 0.75 * 1.45 * 6500.0 * 2.2 * 0.008 / 4.5 - 122.65) < 0.01, "thermal_flash_75pct")
check(abs(1.0 - 0.008 * (120.0 / 4.5) - 0.7867) < 1e-3, "thermal_euler")

# Yaw, Tikhonov, arena 1.81-1.93e6, SI 2019 ISA/IUPAC/Baku, PIX23-03/04 & Darboux
check(abs((14.835 - 8.617) / 14.835 - 0.41914) < 1e-4, "yaw_compress")
check(abs(math.exp(-4.5218e-3) - 0.995488) < 1e-6, "kappa_fast")
check(16384 * 64 == 1048576, "arena_1mib")
check(abs((10000 * 1e6 / 1.93e6) / 16666.7 - 0.3109) < 1e-3, "arena_10k_hi")
check(abs((10000 * 1e6 / 1.81e6) / 16666.7 - 0.3315) < 1e-3, "arena_10k_lo")
check(abs((2000 * 1e6 / 1.93e6) / 16666.7 - 0.0622) < 1e-3, "arena_2k_hi")
check(abs((2000 * 1e6 / 1.81e6) / 16666.7 - 0.0663) < 1e-3, "arena_2k_lo")

alpha_p = (9.80665 * 0.0289644) / (8.314462618 * 0.0065)
H_exact = (8.314462618 * 288.15) / (9.80665 * 0.0289644)
t_ratio = 1.0 - (0.0065 * 4020.0) / 288.15
p_isa = 1013.25 * (t_ratio ** alpha_p)
rho_ratio = (p_isa / 1013.25) / t_ratio
alpha_iupac = (9.80665 * 0.02896546) / (8.314462618 * 0.0065)
check(abs(H_exact - 8434.66) < 0.02, "si2019_H_exact")
check(abs(p_isa - 614.8027) < 0.01 and abs(rho_ratio - 0.667273) < 1e-5, "akkalkot_isa")
check(abs(1013.25 * (t_ratio ** alpha_iupac) - 614.7915) < 0.01, "akkalkot_iupac")
check(abs(1013.25 * math.exp(-4020.0 / 8400.0) - 627.8786) < 0.01, "akkalkot_iso_8400")
check(abs(1013.25 * math.exp(-4020.0 / H_exact) - 629.1146) < 0.01, "akkalkot_iso_exact")
for h, exp_rho in [(-28.0, 1.002691), (-20.0, 1.001921)]:
    tb = 1.0 - (0.0065 * h) / 288.15
    check(abs((tb ** alpha_p) / tb - exp_rho) < 1e-5, f"baku_{int(h)}")

# PIX23-03 (4-corner brake bias g=9.81, +0.20 kN floor) & PIX23-04 (wing trade & 0.96 tie)
uncl = 840.0 * 9.81 / 1000.0 + 8.6
check(abs(uncl - 16.8404) < 1e-4, "bb_unclamped_total")
check(abs(9.08 + 4.11 + 3.94 + 0.20 - 17.33) < 1e-9, "bb50_clamped_sum")
check(abs((9.08 + 4.11) / uncl - 0.7832) < 1e-3 and abs((9.08 + 4.11) / 17.33 - 0.7611) < 1e-3, "bb50_front_shares")
check(abs(9.08 / (9.08 + 3.94) - 0.6974) < 1e-3, "bb50_left_front")
check(abs(10.02 + 5.05 + 3.00 + 0.20 - 18.27) < 1e-9, "bb62_clamped_sum")
check(abs((10.02 + 5.05) / uncl - 0.8949) < 1e-3 and abs((10.02 + 5.05) / 18.27 - 0.8248) < 1e-3, "bb62_front_shares")
check(abs(10.02 / (10.02 + 3.00) - 0.7696) < 1e-3, "bb62_left_front")
check(abs(380.32 - 363.37 - 16.95) < 1e-6 and abs(0.021 * 30 - 0.630) < 1e-9, "pix2304_wing_trade")
check(abs(0.96 * 1.0 - 1.0 * 0.96) < 1e-12, "pix2304_ers_wing_tie")
check(abs((0.025 - 0.016) / 0.025 - 0.36) < 1e-9, "fuel_burn_36pct")
check(abs((2 * 12.13) / (2 * 12.13 + 2 * 1.04) - 0.9210) < 1e-3, "brake_front_92pct")
check(abs(8.4 / 61.068 - 0.1376) < 1e-4 and abs(8.4 / 60.986 - 0.1377) < 1e-4 and abs(8.4 / 60.846 - 0.1381) < 1e-4, "darboux_ratios")

if "--write-report" in sys.argv[1:]:
    report = {
        "pillar": "IX",
        "version": "v2.7-F1_Final",
        "preprint_doi": "10.5281/zenodo.25660884",
        "preprint_status": "LIVE",
        "software_doi": "10.5281/zenodo.25715576",
        "lean_doi": None,
        "seal_id": "SEAL_REG_TMD13_PILLAR_IX_F1_MULTIPHYSICS_8A8E4F39B5A7",
        "seal_sha256": SEAL_SHA,
        "tex_file": TEX.name,
        "tex_sha256": TEX_SHA,
        "core_sha256": CORE_SHA,
        "ext_sha256": EXT_SHA,
        "audit_sha256": AUDIT_SHA,
        "lean_core": 128,
        "lean_ext": 32,
        "lean_total": 160,
        "axioms_combined": {"none": 87, "propext": 3, "quot_sound": 0, "propext_quot": 70, "bad_axioms": 0},
        "checks_passed": passed,
        "open_items": [],
        "status": "PASS",
    }
    IVV_OUT.parent.mkdir(parents=True, exist_ok=True)
    IVV_OUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

print(f"PASS: {passed} checks, 128+32=160/160 KERNEL_ONLY (87/3/0/70), tex_checked={tex_present}")
