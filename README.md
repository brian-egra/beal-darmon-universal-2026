# Sharp Support-Dependent Exponent Bounds for Generalized Fermat Equations and Unconditional Prime Forcing on $x^7 + y^7 = z^p$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026  
**MSC 2020:** Primary `11D41`, `11J86`; Secondary `11F80`, `11G30`, `68V20`

## Overview

This repository accompanies the preprint [`paper/main.pdf`](paper/main.pdf) and provides a complete, self-contained verification package combining:

1. **Zero-dependency Lean 4.35.0 formalization** ([`lean/BealDarmonUniversal2026.lean`](lean/BealDarmonUniversal2026.lean)): `24` standalone kernel-checked theorems (zero external imports, zero Mathlib, zero unfinished proofs, standard core axioms `propext`, `Classical.choice`, `Quot.sound` only).
2. **Standalone PARI/GP certificate replay** ([`verifier/verify_darmon_certificates.gp`](verifier/verify_darmon_certificates.gp)): independently recomputes from scratch every hyperelliptic Frobenius characteristic polynomial, symbolic discriminant, $[1,2,\dots,2]$ factorization pattern, $\mathrm{Frob}_{q^g}$ resultant, and Frey elliptic curve conductor reported in Part II.
3. **Standalone zero-`assert` Python verifier & negative-control tamper suite** ([`verifier/verify_all.py`](verifier/verify_all.py), [`verifier/run_tamper_tests.py`](verifier/run_tamper_tests.py)): immune to `PYTHONOPTIMIZE=1` (`0` `ast.Assert` nodes across all scripts), verifying all Part I simplex/polylog/36-case coprime triple audits, Part II algebraic/modulus/density identities, cross-checking the PARI/GP replay log, and confirming non-zero exit rejection across `7` real negative-control tamper tests (`6` Python + `1` PARI/GP).

> **Open-problem status:** Both the Universal Beal Conjecture ($A^x + B^y = C^z$, pairwise coprime $A, B, C \ge 2$, $x, y, z \ge 3$) and the complete elimination of the $2 \mid ab$ branch of $x^7 + y^7 = z^p$ remain **open**.

---

## Summary of Main Results

### Part I — Universal Effective `abc`-for-Powers

Let $A^x + B^y = C^z$ ($A, B, C \ge 2$ pairwise coprime, $x, y, z \ge 3$), $R = \operatorname{rad}(ABC)$, $L = \log R$, $l = \log\log R$, and relabel $((A,x),(B,y),(C,z))$ as $((E,e_E),(O_1,e_1),(O_2,e_2))$ with $2 \mid E$ and $O_1, O_2$ odd. Write $k_i = \omega(O_i) \ge 1$, $k_E = \omega(E) \ge 1$, and $r_E = \log(\operatorname{rad}(E)/P^+(E)) / L$.

- **Theorem A (Sharp General $(k_1, k_2)$ Bounds & Unconditional $R^{2/3}$ Product Collapse):**
  $$\operatorname{mid}(x, y, z) \le R^{\frac{1 - r_E}{k_1 + k_2 + 1}} \exp\!\bigl(O(\sqrt{L l})\bigr), \qquad
  x y z \le R^{(1 - r_E)\max\!\left(\frac{1}{\min(k_1, k_2) + 2},\; \frac{2}{k_1 + k_2 + 1}\right)} \exp\!\bigl(O(\sqrt{L l})\bigr),$$
  with both simplex exponents algebraically sharp. In particular:
  - **Unconditionally for all coprime triples:** $x y z \le R^{2/3} \exp(O(\sqrt{L l}))$ and $\operatorname{mid}(x, y, z) \le R^{1/3} \exp(O(\sqrt{L l}))$ (taking $\min(x, y, z) \le \exp(O(\sqrt{L l}))$ directly from Pastén 2024).
  - **For all composite-odd triples $(k_1, k_2) \neq (1, 1)$:** $\operatorname{mid}(x, y, z) \le R^{1/4}\exp(O(\sqrt{L l}))$ and $x y z \le R^{1/2}\exp(O(\sqrt{L l}))$.
  - **Exact $(1, 1)$ four-condition dichotomy:** Even when $(k_1, k_2) = (1, 1)$, both $\max(x, y, z) \le R^{1/4}\exp(O(\sqrt{L l}))$ and $x y z \le R^{1/2}\exp(O(\sqrt{L l}))$ hold unless $p_1 > R^{1/4}$, $p_2 > R^{1/4}$, $P^+(E) > R^{1/4}$, and $\operatorname{rad}(E)/P^+(E) < R^{1/4}$ hold simultaneously.

- **Theorem B (Residual $(1, 1)$ Pure-Polylogarithmic Collapse & $(k_E, q_2, \delta)$ Dichotomy):**
  - Pure two-logarithm Bugeaud–Laurent (1996) + Stewart–Yu (2001) bound (independent of $k_E$, zero Pastén):
    $$\min(x, y, z) \le e_E \le e_E v_2(E) \le \frac{16}{3(\log 2)^4}(1 + o(1))(\log R)^4 \approx 23.105(1 + o(1))(\log R)^4,$$
    saving $> 24.6$ orders of magnitude over $\exp(\frac{4}{\sqrt{3}}\sqrt{L l})$ at $R = 10^{100}$ and $> 119.0$ orders at $R = 10^{1000}$.
  - Pure polylog total-height bound $\log C_{\max} \ll \left(k_E \frac{P^+(E)}{(\log P^+(E))^3} + 1\right)(\log R)^4 \ll P^+(E)(\log R)^5$, fixed-$k_E$ pure polylog collapse $\log C_{\max} \ll_{k_E} R^{(1-r_E)/3}(\log R)^{k_E+3}$, exact smallest-odd-prime threshold $q_2 \ge R^{1/(4(k_E-2))}$ ($k_E \ge 3$), and PNT primorial threshold $\delta > 1/4$ (strictly beating $(1/4, 1/2)$, with $R^{1/4+o(1)}, R^{1/2+o(1)}$ at $\delta = 1/4$ and honest sharpness at $r_E = o(1)$).

### Part II — Darmon's Program

- **Theorem C (Universal All-Odd-$r$ $[1, 2, \dots, 2]$ Splitting, $\alpha_q \in 2\mathcal{O}_{K_r}$, and $p < \sqrt{q}$ Weil Law):**
  For every odd prime $r = 2g + 1 \ge 3$ and prime $q \equiv -1 \pmod r$, $F_r^-(x; A, B)$ splits over $\mathbb{F}_q$ with exact degree pattern $[1, 2, \dots, 2]$ whenever $q \nmid AB(A^r + B^r)$, driven by $\operatorname{disc}(g_j) = (A + B)^2 (t_j^2 - 4)$ with $t_j^2 - 4 \notin (\mathbb{F}_q^\times)^2$. This forces $\mathrm{Frob}_q^2 = \mathrm{Id}$ on $J_r^-(A, B)[2]$, $\alpha_q \in 2\mathcal{O}_{K_r}$ identically, and the strict sharpened Weil bound $p < \sqrt{q}$ whenever $\alpha_q \in p\mathcal{O}_{K_r} \setminus \{0\}$ ($p$ odd).

- **Theorem D (100% Unconditional 16-Prime Forcing on Open $x^7 + y^7 = z^p$):**
  Directly from Billerey–Chen–Dieulefait–Freitas (*Math. Comp.* 2025, Theorem 1.4(1)–(2)) with **zero** Big Image Conjecture:
  - For every prime $p \ge 11$ ($p \notin \{13, 41, 97, 293, 881\}$): $M_7 = 133{,}457{,}342{,}330 = 2 \cdot 5 \cdot 13 \cdot 41 \cdot 97 \cdot 293 \cdot 881 \mid ab$ (survival $1/1{,}400{,}846{,}643 < 7.14 \times 10^{-10}$).
  - For every prime $p \ge 71$ (outside at most the single prime $q = p$ if $p \in \{97, \dots, 937\}$):
    $$M_{16} = 495{,}430{,}855{,}357{,}792{,}529{,}189{,}016{,}822{,}498{,}811{,}730 \approx 4.954 \times 10^{35} \mid ab,$$
    with exact primitive $2 \mid ab$ survival fraction $1 / D_{15} = 1 / 10{,}354{,}820{,}789{,}825{,}048{,}661{,}061{,}611{,}799{,}125 < 9.66 \times 10^{-32}$ (over $31$ nines eliminated unconditionally).

- **Theorem E (Conditional CM-Forcing Extensions under $(\mathrm{CM}_{r, p})$):**
  Covers $x^5 + y^5 = z^p$ ($13{,}398 = 2 \cdot 3 \cdot 7 \cdot 11 \cdot 29 \mid ab$ for $p \ge 13, p \neq 29$), $x^{11} + y^{11} = z^p$ ($152{,}490 = 2 \cdot 3 \cdot 5 \cdot 13 \cdot 17 \cdot 23 \mid ab$ for $p > 3719$), universal Sophie Germain $q = 2r + 1$ collapse (proved for all odd Sophie Germain $r \ge 5$, replayed for $r \in \{5, 11, 23, 29\}$), and universal $q = 3$ collapse across $r \equiv 11 \pmod{12} \le 131$.

---

## Exact Verification Boundary

| Layer | Files | Scope |
|---|---|---|
| **Lean 4.35.0** | `lean/BealDarmonUniversal2026.lean`, `lean/verify_lean.sh`, `lean/lean_verify.log` | `24` standalone theorems: parity permutation & $2^{e_E+1}$ divisibility; $\operatorname{mid}_3 \le \max(a, \min(b, c))$; list-induction radical bounds; exact $(k_1, k_2)$ simplex extrema & vertex sharpness; $(1, 1)$ 4-condition dichotomy; $4/\sqrt{3}$ & $K_2/36$ folding; $q_2$/primorial thresholds; Dickson root $B - A$; quadratic-factor discriminant identity; algebraic Weil norm step $(2p)^{2g} < (4q)^g \Rightarrow p^2 < q$; Sophie Germain & mod-$3$ collapses; same-sign Freitas syzygies; universal-$p$ Euclid prime exclusions ($r = 5, 7, 11$) & $D_{15} > 10^{31}$. |
| **PARI/GP** | `verifier/verify_darmon_certificates.gp`, `verifier/gp_certificates.log` | From-scratch replay of symbolic discriminants ($r = 3, 5, 7$), $[1, 2, \dots, 2]$ factorizations, all $14$ primes $q \equiv 13 \pmod{28} \le 937$ plus $q = 5$ for $r = 7$, exact $\mathrm{Frob}_{q^g}$ resultants & split traces for $r = 5, 11$, Sophie Germain $r \in \{5, 11, 23, 29\}$, $q = 3$ for $r \equiv 11 \pmod{12} \le 131$, and same-sign $E^{(1)}, E^{(2)}$ $\mathfrak{q}_2$-conductors over $K_7$ at representatives $(0,1), (2,1), (4,1)$. |
| **Python** | `verifier/verify_all.py`, `verifier/run_tamper_tests.py`, `verifier/verification_log.txt` | Zero-`assert` (`PYTHONOPTIMIZE=1`) verification of all $21$ pairs $(k_1, k_2)$, residual $(1, 1)$ polylog & $(k_E, q_2)$ tables, $36$-case benchmark suite of coprime power triples, textual cross-check of committed GP log, and `7` negative-control tamper tests. |
| **Cited Literature** | See `paper/main.tex` bibliography | Bugeaud–Laurent (1996), Matveev (2000), Stewart–Yu (2001), Yu (2007), Laurent (2008), Pastén (2024 *JNT* & *Inventiones*), Gherga–Siksek (2025), Billerey–Chen–Dieulefait–Freitas (*Trans. AMS* 2019, *Crelle* 2025, *Math. Comp.* 2025). Not re-proved in Lean. |

---

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── SHA256SUMS.txt
├── lean/
│   ├── BealDarmonUniversal2026.lean
│   ├── lean_verify.log
│   └── verify_lean.sh
├── paper/
│   ├── main.pdf
│   └── main.tex
└── verifier/
    ├── gp_certificates.log
    ├── run_tamper_tests.py
    ├── verification_log.txt
    ├── verify_all.py
    └── verify_darmon_certificates.gp
```

---

## Quickstart Verification

### 1. Verify All 24 Standalone Lean 4.35.0 Theorems

```bash
./lean/verify_lean.sh
```

### 2. Replay All PARI/GP Certificates and Run Python + Negative-Control Suite

```bash
gp -q verifier/verify_darmon_certificates.gp > verifier/gp_certificates.log
PYTHONOPTIMIZE=1 python3 -O verifier/verify_all.py
PYTHONOPTIMIZE=1 python3 -O verifier/run_tamper_tests.py
```

### 3. Verify SHA-256 Checksums

```bash
shasum -a 256 -c SHA256SUMS.txt
```

### 4. Rebuild the Preprint PDF

```bash
cd paper
pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

MIT License (see [`LICENSE`](LICENSE)).
