# An Explicit Improvement on the Asymptotic Lower Bound for the Rectilinear Crossing Number of $K_n$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026

## Main Result

We establish an explicit, unconditional lower bound strictly improving upon the standing published constant $277/729 = 0.3799725651577503\ldots$ (Ábrego–Cetina–Fernández-Merchant–Leaños–Salazar, *Discrete & Computational Geometry* 48, 2012) for the asymptotic rectilinear crossing number constant $\overline{\nu}^* = \lim_{n \to \infty} \overline{\mathrm{cr}}(K_n)/\binom{n}{4}$:

$$\overline{\nu}^* \;\ge\; \frac{1121609711130013729035045869727778847972149724646600196665721354061959427023176043475249603563832221175266088153970549956524226707}{2951817119413349665532557692344340401654275809113351316538275184780869132765209025673307038099160732384832471552522906022617022464} \;=\; 0.3799726289794419\ldots \;>\; \frac{277}{729},$$

a strict improvement of $+6.38216915\ldots \times 10^{-8}$ above $277/729$ that captures $99.9997\%$ of the continuous ODE gain ceiling above $277/729$ (numerically computed via high-precision power series as $0.3799726289796297\ldots$, i.e., $+6.38218793\ldots \times 10^{-8}$ above $277/729$) obtained by combining the odd-$n$ central-band crossing-degree identity with the Crossing Lemma constant $648/17689$ of Büngener–Franz–Kaufmann–Pfister (GD 2026 / LIPIcs 396, Theorem 17 and its proof, pp. 33:13–33:14; `arXiv:2505.24364v2`) and AFMLS (2012, Corollary 3).

### Summary Table Across Crossing Lemma Constants

*(All decimal lower bounds below are strictly floor-truncated so each displayed decimal satisfies $\text{decimal} < \text{exact fraction}$.)*

| Crossing Lemma Input | Cutoff $t_0 = (p/q)^2$ | Exact Unconditional Lower Bound | Gain over $277/729$ |
|---|---:|---:|---:|
| Elementary (`1/64`) | $(7/25)^2 = 49/625$ | `0.3799725659686057...` | $+8.1085 \times 10^{-10}$ |
| Ackerman (2019, `1/29`) | $(11/30)^2 = 121/900$ | `0.3799726117999288...` | $+4.6642 \times 10^{-8}$ |
| Büngener–Kaufmann (2026 JGAA Thm. 1 / arXiv v2 Thm. 7, `1500/41209`) | $(37/99)^2 = 1369/9801$ | `0.3799726268988438...` | $+6.1741 \times 10^{-8}$ |
| **Büngener–Franz–Kaufmann–Pfister (GD 2026, Thm. 17 & proof, `648/17689`)** | **$(115/307)^2 = 13225/94249$** | **`0.3799726289794419...`** | **$+6.3821 \times 10^{-8}$** |

*(Prior-art note: Combining Dey (1998, Theorem 4.2) with AFMLS (2012, Theorem 3) qualitatively implies $\overline{\nu}^* > 277/729$. The contribution here is an explicit, self-contained rational constant and its machine-checked polynomial subsolution derivation, using odd $n$ only and the classical non-halving $k$-edge crossing identities of Andrzejak–Aronov–Har-Peled–Seidel–Welzl (SoCG 1998) and Wagner (2008). For reference, the standing explicit asymptotic upper bound remains $43317371729896 / 113858494707069 = 0.3804491868730687\ldots$ due to Aichholzer et al. (2020).)*

---

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained manuscript.
- `lean/RectilinearLower2026.lean`: Standalone zero-import, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization of the integer arithmetic, concrete finite-geometric, Bernstein-positivity, and exact rational bound components.
- `scripts/verify_lower_bound.py`: Exact rational Python verifier (`fractions.Fraction`, floor-truncated decimal output, zero `assert` statements, immune to `PYTHONOPTIMIZE=1`) with 6 negative-control tamper self-tests.
- `SHA256SUMS.txt`: Cryptographic checksums for all artifacts.
- `LICENSE`: MIT License.

---

## Exact Verification Scope (No Overclaiming)

| Component | Verification Method |
|---|---|
| Cube-root bounds $C_{\mathrm{rat}}^3 \ge c_{\mathrm{CL}}$ (`CL(64)`, `CL(29)`, `BK24`, `GD26`) | Lean 4.35.0 kernel (`decide`, zero axioms) & `verify_lower_bound.py` |
| Universal integer Bernstein positivity of the cleared-denominator integer polynomials for $P(u) > 0$ and residual $R(u) \ge 0$ on $\mathbb{Z}_{\ge 0}^2$ | Lean 4.35.0 kernel (`RectilinearLower2026.lean`, standard axioms only) & `verify_lower_bound.py` |
| Exact $P(u_0)$ evaluations, domain checks $9(p/q)^6 \le 1$, exact rational lower bounds $> 277/729$, and 16-digit floor-truncated decimal bounds for all 4 tiers | Lean 4.35.0 kernel & `verify_lower_bound.py` |
| Universal finite-$n$ discrete Abel summation (`List Int`) and standalone integer arithmetic flip-update identities (not linked to point sets) | Lean 4.35.0 kernel (`RectilinearLower2026.lean`) |
| Exact pairwise and central-band identities incl. $k = -1$ (full $K_n$) on five concrete non-convex integer point sets $n = 6,7,8,9,10$ | Lean 4.35.0 kernel (pure `rfl`, zero `native_decide`) & Python ($n = 5, 7, 9, 11$) |
| General-$n$ convex base cases, continuous-motion homotopy, odd-$n$ Helly selection, real-interval substitution in $\mathbb{R}[\alpha,\beta]$, ODE comparison on $[0, t_0]$, external theorems (AFMLS 2012 Cor. 3 & Thm. 3, Andrzejak et al. 1998, Wagner 2008, Ackerman 2019, Büngener–Kaufmann 2026, Büngener–Franz–Kaufmann–Pfister GD 2026) | Complete analytic proof and citations in `paper/main.tex` |

---

## Reproducing All Checks

```bash
# 1. Exact rational verification + 6 negative-control self-tests (immune to -O / PYTHONOPTIMIZE=1)
PYTHONOPTIMIZE=1 python3 scripts/verify_lower_bound.py

# 2. Standalone Lean 4.35.0 kernel verification (zero imports, zero sorry, zero native_decide)
#    Prints axioms for all main theorems; all depend exclusively on standard core Lean axioms
#    (subset of {propext, Classical.choice, Quot.sound}).
lean lean/RectilinearLower2026.lean

# 3. Verify artifact checksums
shasum -a 256 -c SHA256SUMS.txt
```
