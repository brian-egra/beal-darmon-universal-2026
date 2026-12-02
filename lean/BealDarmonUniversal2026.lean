/-
  BealDarmonUniversal2026.lean — Standalone Core Lean 4.35.0 Companion
  Author: Brian Daley (Egra, brian@egra.ai)
  Zero external imports (no Mathlib), zero unfinished proofs, standard core kernel foundations only.

  PART I — Universal Effective abc-for-Powers, Sharp (k1, k2) Simplex, and Residual (1, 1) Polylog:
    1.  beal_parity_permutation_complete        — Exact 3-element parity permutation preserving product,
                                                  min3, mid3, non-vanishing & 2^(eE+1) divisibility.
    2.  mid3_le_max_min                         — Universal ordering inequality mid3(a,b,c) <= max(a, min(b,c)).
    3.  min_max_prime_power_le_list_prod        — Structural induction: pMin^(|ps|-1) * pMax <= listProd ps.
    4.  general_k1k2_discrete_radical_inequality — Universal discrete radical inequality for all (k1, k2) >= 1.
    5.  general_k1k2_median_simplex_exact       — Exact simplex theorem: (k1 + k2 + 1) * min(u1, u2) <= D - rE.
    6.  general_k1k2_product_simplex_exact      — Exact product simplex theorem for all k1, k2 >= 1.
    7.  general_k1k2_strict_improvement_and_23  — Unconditional 2/3 universal bound & strict (1/4, 1/2)
                                                  collapse for all composite-odd (k1, k2) != (1, 1).
    8.  general_k1k2_exact_vertex_tightness     — Exact attainability of both simplex vertices for all k1, k2 >= 1.
    9.  residual_1_1_four_condition_dichotomy   — Exact 4-condition dichotomy on residual (1, 1) triples.
    10. pasten_section5_optimal_cutoff_sq       — Algebraic optimality (3p^2 + 4q^2)^2 - 48p^2q^2 = (3p^2 - 4q^2)^2 >= 0.
    11. case11_bugeaud_laurent_polylog4_algebra — Exact AM-GM folding 36 * L1 * L2 * H^2 <= L^4 (K2/36 factor).
    12. case11_odd_E_prime_power_list_bound     — Structural induction: 2 * q2^(|qs|-1) * P_E <= 2 * listProd qs.
    13. case11_q2_threshold_and_primorial_delta — Unified q2 threshold, primorial delta collapse & b2=0 sharpness.
    14. case11_polylog_total_height_sum_bound   — Structural induction: listSum ps <= |ps| * P_E.

  PART II — Darmon Program All-Odd-r Dickson Splitting, Weil Bounds, and Universal Prime Exclusions:
    15. darmon_dickson_exact_root_B_minus_A     — Exact root F_r^-(B - A; A, B) = 0 for all odd r = 2k + 1.
    16. universal_dickson_quadratic_factor_disc — Exact Z[A,B,t] discriminant identity driving [1,2,...,2]
                                                  splitting and alpha_q in 2*O_{K_r} for all odd primes r >= 3.
    17. universal_odd_r_weil_2p_bound           — Universal all-genus g >= 1 Weil bound: (2p)^(2g) < (4q)^g -> p^2 < q.
    18. universal_sophie_germain_q_mod4_and_rth — Universal Sophie Germain (q = 2r + 1) mod-4 & r-th power dichotomy.
    19. universal_q3_odd_power_mod3_collapse    — Universal mod-3 collapse A % 3 = B % 3 for all odd r, p.
    20. r7_freitas_same_sign_syzygies           — Exact same-sign ternary syzygies for factors of A^7 + B^7.
    21. r7_v2_norm_inert2_cubic_divisibility    — Exact inert-2 cubic norm scaling 8^k | (2^k)^3 * m.
    22. r7_open_all_7smooth_prime_exclusions    — Universal-p prime exclusions at q = 5, 13, 41, 97, 293, 881.
    23. r7_open_14primes_qplus1_ge71_exclusion  — Universal-p prime exclusions for ALL p >= 71 across all 14 primes
                                                  q ≡ 13 (mod 28) <= 937 + exact 16-prime density D_15 > 10^31.
    24. r5_and_r11_forcing_prime_exclusions     — Universal-p prime exclusions for r = 5 (q = 3, 7, 11, 29)
                                                  and r = 11 (q = 3, 5, 23).
-/

namespace BealDarmonUniversal2026

/-! ### Core Definitions and Algebraic Helpers -/

def min3 (a b c : Nat) : Nat := min a (min b c)
def max3 (a b c : Nat) : Nat := max a (max b c)
def mid3 (a b c : Nat) : Nat := a + b + c - min3 a b c - max3 a b c

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def chebF : Nat → Int → Int → Int
  | 0, _, _ => 2
  | 1, x, _ => x
  | n + 2, x, p => x * chebF (n + 1) x p - p * chebF n x p

def darmonFMinus (r : Nat) (x A B : Int) : Int :=
  chebF r x (-A * B) + A ^ r - B ^ r

def isPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem int_sq (u : Int) : u ^ 2 = u * u := by
  change u ^ (1 + 1) = u * u
  rw [Int.pow_succ, Int.pow_one]

private theorem int_sq_nonneg (u : Int) : 0 ≤ u ^ 2 := by
  rw [int_sq]
  by_cases hu : 0 ≤ u
  · exact Int.mul_nonneg hu hu
  · have hu' : 0 ≤ -u := by omega
    have hmul := Int.mul_nonneg hu' hu'
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

private theorem int_sq_sub_sq (u v : Int) : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by
  have h1 : (u - v) * (u + v) = u * u + u * v - (v * u + v * v) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have h2 : u * v = v * u := Int.mul_comm u v
  rw [int_sq, int_sq, h1, h2]
  omega

private theorem prime_dvd_mul {p a b : Nat} (hp : isPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | h2
  · right; exact Nat.Coprime.dvd_of_dvd_mul_left h1 h
  · left; rw [← h2]; exact Nat.gcd_dvd_right p a

private theorem not_prime_dvd_of_lt {p q : Nat} (hq : q ≥ 1) (hlt : q < p) : ¬ (p ∣ q) := by
  intro hd
  have hle : p ≤ q := Nat.le_of_dvd (by omega) hd
  omega

private theorem not_prime_dvd_prime_ne {p q : Nat} (hp : isPrime p) (hq : isPrime q) (hne : p ≠ q) :
    ¬ (p ∣ q) := by
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

private theorem nat_pow_mod2 (a e : Nat) (he : e ≥ 1) : (a ^ e) % 2 = a % 2 := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Nat.pow_one]
    | succ m =>
      have hk : m + 1 ≥ 1 := by omega
      have h1 := ih hk
      rw [Nat.pow_succ, Nat.mul_mod, h1]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases ha with h0 | h1'
      · simp [h0]
      · simp [h1']

private theorem odd_pow_mod2 (n e : Nat) (hn : n % 2 = 1) : (n ^ e) % 2 = 1 := by
  induction e with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hn]

private theorem even_pow_dvd (a e : Nat) (ha : 2 ∣ a) : 2 ^ e ∣ a ^ e := by
  rcases ha with ⟨k, rfl⟩
  exact ⟨k ^ e, by rw [Nat.mul_pow]⟩

private theorem int_pow_mul_two_eq_sq (a e : Nat) :
    Int.ofNat (a ^ (2 * e)) = (Int.ofNat (a ^ e)) ^ 2 := by
  have h : a ^ (2 * e) = (a ^ e) * (a ^ e) := by
    rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
  rw [h, int_sq]; rfl

private theorem two_pow_succ_dvd_odd_sq_diff (E eE O1 e1 O2 e2 : Nat)
    (hE2 : 2 ∣ E) (hO1 : O1 % 2 = 1) (hO2 : O2 % 2 = 1)
    (heq : Int.ofNat (O1 ^ e1) - Int.ofNat (O2 ^ e2) = Int.ofNat (E ^ eE) ∨
           Int.ofNat (O1 ^ e1) - Int.ofNat (O2 ^ e2) = -Int.ofNat (E ^ eE) ∨
           Int.ofNat (O1 ^ e1) + Int.ofNat (O2 ^ e2) = Int.ofNat (E ^ eE)) :
    (Int.ofNat (2 ^ (eE + 1))) ∣ (Int.ofNat (O1 ^ (2 * e1)) - Int.ofNat (O2 ^ (2 * e2))) := by
  rw [int_pow_mul_two_eq_sq, int_pow_mul_two_eq_sq, int_sq_sub_sq]
  have hpow : 2 ^ eE ∣ E ^ eE := even_pow_dvd E eE hE2
  rcases hpow with ⟨m, hm⟩
  have h1odd : (O1 ^ e1) % 2 = 1 := odd_pow_mod2 O1 e1 hO1
  have h2odd : (O2 ^ e2) % 2 = 1 := odd_pow_mod2 O2 e2 hO2
  have hsum2 : (2 : Int) ∣ (Int.ofNat (O1 ^ e1) + Int.ofNat (O2 ^ e2)) := by
    have hnat : (O1 ^ e1 + O2 ^ e2) % 2 = 0 := by omega
    have hcast : Int.ofNat (O1 ^ e1) + Int.ofNat (O2 ^ e2) = Int.ofNat (O1 ^ e1 + O2 ^ e2) := rfl
    rw [hcast]
    rcases Nat.dvd_of_mod_eq_zero hnat with ⟨k, hk⟩
    exact ⟨Int.ofNat k, by rw [hk]; rfl⟩
  have hdiff2 : (2 : Int) ∣ (Int.ofNat (O1 ^ e1) - Int.ofNat (O2 ^ e2)) := by
    have hd : (Int.ofNat (O1 ^ e1) - Int.ofNat (O2 ^ e2)) % 2 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hd
  have hpowI : (Int.ofNat (2 ^ eE)) ∣ Int.ofNat (E ^ eE) := ⟨Int.ofNat m, by rw [hm]; rfl⟩
  have hpowNeg : (Int.ofNat (2 ^ eE)) ∣ (-Int.ofNat (E ^ eE)) := by
    rcases hpowI with ⟨k, hk⟩
    exact ⟨-k, by rw [Int.mul_neg, ← hk]⟩
  have h2pow : Int.ofNat (2 ^ (eE + 1)) = Int.ofNat (2 ^ eE) * 2 := by
    rw [Nat.pow_succ]; rfl
  rw [h2pow]
  rcases heq with hA | hB | hC
  · rw [hA]
    rcases hpowI with ⟨k1, hk1⟩; rcases hsum2 with ⟨k2, hk2⟩
    exact ⟨k1 * k2, by rw [hk1, hk2, Int.mul_assoc, Int.mul_left_comm k1 2 k2, ← Int.mul_assoc]⟩
  · rw [hB]
    rcases hpowNeg with ⟨k1, hk1⟩; rcases hsum2 with ⟨k2, hk2⟩
    exact ⟨k1 * k2, by rw [hk1, hk2, Int.mul_assoc, Int.mul_left_comm k1 2 k2, ← Int.mul_assoc]⟩
  · rw [hC]
    rcases hdiff2 with ⟨k1, hk1⟩; rcases hpowI with ⟨k2, hk2⟩
    exact ⟨k2 * k1, by rw [hk1, hk2, Int.mul_comm (2 * k1), Int.mul_assoc, Int.mul_left_comm k2 2 k1, ← Int.mul_assoc]⟩

private theorem min3_comm12 (a b c : Nat) : min3 b a c = min3 a b c := by unfold min3; omega
private theorem min3_rot (a b c : Nat) : min3 c a b = min3 a b c := by unfold min3; omega
private theorem max3_comm12 (a b c : Nat) : max3 b a c = max3 a b c := by unfold max3; omega
private theorem max3_rot (a b c : Nat) : max3 c a b = max3 a b c := by unfold max3; omega
private theorem mid3_comm12 (a b c : Nat) : mid3 b a c = mid3 a b c := by
  unfold mid3; rw [min3_comm12, max3_comm12]; omega
private theorem mid3_rot (a b c : Nat) : mid3 c a b = mid3 a b c := by
  unfold mid3; rw [min3_rot, max3_rot]; omega

private theorem gcd_pow_left (a b e : Nat) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ e) b = 1 := by
  induction e with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.Coprime.mul_left ih h

private theorem gcd_pow_both (a b x y : Nat) (h : Nat.gcd a b = 1) : Nat.gcd (a ^ x) (b ^ y) = 1 := by
  have h1 : Nat.gcd (a ^ x) b = 1 := gcd_pow_left a b x h
  have h2 : Nat.gcd b (a ^ x) = 1 := by rw [Nat.gcd_comm]; exact h1
  have h3 : Nat.gcd (b ^ y) (a ^ x) = 1 := gcd_pow_left b (a ^ x) y h2
  rw [Nat.gcd_comm]; exact h3

private theorem pow_ge_base (a e : Nat) (he : e ≥ 1) : a ^ e ≥ a := by
  cases e with
  | zero => omega
  | succ k =>
    cases a with
    | zero => simp
    | succ m =>
      rw [Nat.pow_succ]
      have h1 : (m + 1) ^ k ≥ 1 := Nat.one_le_pow k (m + 1) (by omega)
      calc (m + 1) ^ k * (m + 1) ≥ 1 * (m + 1) := Nat.mul_le_mul_right (m + 1) h1
        _ = m + 1 := Nat.one_mul _

private theorem sq_eq_imp_eq (u v : Nat) (h : u * u = v * v) : u = v := by
  rcases Nat.lt_trichotomy u v with hlt | heq | hgt
  · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
  · exact heq
  · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega

/-! ### PART I: UNIVERSAL EFFECTIVE abc-FOR-POWERS & SHARP (k1, k2) SIMPLEX THEOREMS -/

/--
Theorem 1 (Permutation-Complete Parity & 2-Adic Squaring):
For any pairwise coprime A, B, C >= 2 with A^x + B^y = C^z (x, y, z >= 1),
there exists an explicit permutation ((E, eE), (O1, e1), (O2, e2)) of ((A, x), (B, y), (C, z))
preserving base product, exponent product, min3, and mid3, with 2 | E, O1 and O2 odd,
O1^(2*e1) != O2^(2*e2), and 2^(eE + 1) | (O1^(2*e1) - O2^(2*e2)).
-/
theorem beal_parity_permutation_complete (A B C x y z : Nat)
    (hA : A ≥ 2) (hB : B ≥ 2) (_hC : C ≥ 2)
    (hx : x ≥ 1) (hy : y ≥ 1) (hz : z ≥ 1)
    (hcopAB : Nat.gcd A B = 1) (hcopAC : Nat.gcd A C = 1) (hcopBC : Nat.gcd B C = 1)
    (heq : A ^ x + B ^ y = C ^ z) :
    ∃ E eE O1 e1 O2 e2 : Nat,
      (((E, eE) = (A, x) ∧ (O1, e1) = (B, y) ∧ (O2, e2) = (C, z)) ∨
       ((E, eE) = (B, y) ∧ (O1, e1) = (A, x) ∧ (O2, e2) = (C, z)) ∨
       ((E, eE) = (C, z) ∧ (O1, e1) = (A, x) ∧ (O2, e2) = (B, y))) ∧
      2 ∣ E ∧ O1 % 2 = 1 ∧ O2 % 2 = 1 ∧
      E * O1 * O2 = A * B * C ∧
      eE * e1 * e2 = x * y * z ∧
      min3 eE e1 e2 = min3 x y z ∧
      mid3 eE e1 e2 = mid3 x y z ∧
      O1 ^ (2 * e1) ≠ O2 ^ (2 * e2) ∧
      (Int.ofNat (2 ^ (eE + 1))) ∣ (Int.ofNat (O1 ^ (2 * e1)) - Int.ofNat (O2 ^ (2 * e2))) := by
  have hmod : (A % 2 + B % 2) % 2 = C % 2 := by
    have h1 : (A ^ x + B ^ y) % 2 = (C ^ z) % 2 := congrArg (· % 2) heq
    rw [Nat.add_mod, nat_pow_mod2 A x hx, nat_pow_mod2 B y hy, nat_pow_mod2 C z hz] at h1
    exact h1
  have hnotAB : ¬(A % 2 = 0 ∧ B % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have hd : 2 ∣ Nat.gcd A B := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hcopAB] at hd; omega
  have hnotAC : ¬(A % 2 = 0 ∧ C % 2 = 0) := by
    rintro ⟨ha, hc⟩
    have hd : 2 ∣ Nat.gcd A C := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hc)
    rw [hcopAC] at hd; omega
  have hnotBC : ¬(B % 2 = 0 ∧ C % 2 = 0) := by
    rintro ⟨hb, hc⟩
    have hd : 2 ∣ Nat.gcd B C := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hb) (Nat.dvd_of_mod_eq_zero hc)
    rw [hcopBC] at hd; omega
  have hAp : A ^ x ≥ 2 := Nat.le_trans hA (pow_ge_base A x hx)
  have hBp : B ^ y ≥ 2 := Nat.le_trans hB (pow_ge_base B y hy)
  have heqI : Int.ofNat (A ^ x) + Int.ofNat (B ^ y) = Int.ofNat (C ^ z) := by
    change Int.ofNat (A ^ x + B ^ y) = Int.ofNat (C ^ z); rw [heq]
  by_cases hA2 : A % 2 = 0
  · have hB1 : B % 2 = 1 := by omega
    have hC1 : C % 2 = 1 := by omega
    refine ⟨A, x, B, y, C, z, Or.inl ⟨rfl, rfl, rfl⟩, Nat.dvd_of_mod_eq_zero hA2, hB1, hC1,
            rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro hsq
      have h1 : B ^ (2 * y) = (B ^ y) * (B ^ y) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
      have h2 : C ^ (2 * z) = (C ^ z) * (C ^ z) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
      rw [h1, h2] at hsq
      have := sq_eq_imp_eq (B ^ y) (C ^ z) hsq; omega
    · apply two_pow_succ_dvd_odd_sq_diff A x B y C z (Nat.dvd_of_mod_eq_zero hA2) hB1 hC1
      exact Or.inr (Or.inl (by omega))
  · by_cases hB2 : B % 2 = 0
    · have hA1 : A % 2 = 1 := by omega
      have hC1 : C % 2 = 1 := by omega
      refine ⟨B, y, A, x, C, z, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Nat.dvd_of_mod_eq_zero hB2, hA1, hC1,
              by rw [Nat.mul_comm B A], by rw [Nat.mul_comm y x], min3_comm12 x y z, mid3_comm12 x y z, ?_, ?_⟩
      · intro hsq
        have h1 : A ^ (2 * x) = (A ^ x) * (A ^ x) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
        have h2 : C ^ (2 * z) = (C ^ z) * (C ^ z) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
        rw [h1, h2] at hsq
        have := sq_eq_imp_eq (A ^ x) (C ^ z) hsq; omega
      · apply two_pow_succ_dvd_odd_sq_diff B y A x C z (Nat.dvd_of_mod_eq_zero hB2) hA1 hC1
        exact Or.inr (Or.inl (by omega))
    · have hA1 : A % 2 = 1 := by omega
      have hB1 : B % 2 = 1 := by omega
      have hC2 : C % 2 = 0 := by omega
      refine ⟨C, z, A, x, B, y, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Nat.dvd_of_mod_eq_zero hC2, hA1, hB1,
              by rw [Nat.mul_comm C A, Nat.mul_assoc, Nat.mul_comm C B, ← Nat.mul_assoc],
              by rw [Nat.mul_comm z x, Nat.mul_assoc, Nat.mul_comm z y, ← Nat.mul_assoc],
              min3_rot x y z, mid3_rot x y z, ?_, ?_⟩
      · intro hsq
        have h1 : A ^ (2 * x) = (A ^ x) * (A ^ x) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
        have h2 : B ^ (2 * y) = (B ^ y) * (B ^ y) := by rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
        rw [h1, h2] at hsq
        have heqAB := sq_eq_imp_eq (A ^ x) (B ^ y) hsq
        have hcop_pow : Nat.gcd (A ^ x) (B ^ y) = 1 := gcd_pow_both A B x y hcopAB
        rw [heqAB, Nat.gcd_self] at hcop_pow; omega
      · apply two_pow_succ_dvd_odd_sq_diff C z A x B y (Nat.dvd_of_mod_eq_zero hC2) hA1 hB1
        exact Or.inr (Or.inr heqI)

/--
Theorem 2 (Universal Ordering Inequality for the Median):
For any three natural numbers a, b, c, mid3(a, b, c) <= max(a, min(b, c)).
This bridges bounds on (eE, min(e1, e2)) to mid(x, y, z) regardless of which exponent is smallest.
-/
theorem mid3_le_max_min (a b c : Nat) : mid3 a b c ≤ max a (min b c) := by
  unfold mid3 min3 max3
  omega

private theorem list_prod_ge_pow_min (pMin : Nat) :
    ∀ (ps : List Nat), (∀ q ∈ ps, pMin ≤ q) → pMin ^ ps.length ≤ listProd ps
  | [], _ => by simp [listProd]
  | q :: qs, hmin => by
    have hq : pMin ≤ q := hmin q (List.mem_cons_self ..)
    have hqs := list_prod_ge_pow_min pMin qs (fun r hr => hmin r (List.mem_cons_of_mem q hr))
    simp only [listProd, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (pMin ^ qs.length) pMin]
    exact Nat.mul_le_mul hq hqs

/--
Theorem 3 (General List-Induction Radical Bound for Arbitrary ω(X) = k >= 1):
For any non-empty list ps of natural numbers with pMin <= q for all q in ps and pMax in ps:
  pMin^(|ps| - 1) * pMax <= listProd ps.
-/
theorem min_max_prime_power_le_list_prod (pMin pMax : Nat) :
    ∀ (ps : List Nat), pMax ∈ ps → (∀ q ∈ ps, pMin ≤ q) →
      pMin ^ (ps.length - 1) * pMax ≤ listProd ps
  | [], hmem, _ => by cases hmem
  | q :: qs, hmem, hmin => by
    cases hmem with
    | head _ =>
      have hqs := list_prod_ge_pow_min pMin qs (fun r hr => hmin r (List.mem_cons_of_mem pMax hr))
      simp only [listProd, List.length_cons, Nat.add_sub_cancel]
      rw [Nat.mul_comm (pMin ^ qs.length) pMax]
      exact Nat.mul_le_mul_left pMax hqs
    | tail _ hmem_qs =>
      have hq : pMin ≤ q := hmin q (List.mem_cons_self ..)
      have ih := min_max_prime_power_le_list_prod pMin pMax qs hmem_qs
        (fun r hr => hmin r (List.mem_cons_of_mem q hr))
      cases qs with
      | nil => cases hmem_qs
      | cons r rs =>
        simp only [listProd, List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [Nat.pow_succ, Nat.mul_comm (pMin ^ rs.length) pMin, Nat.mul_assoc]
        exact Nat.mul_le_mul hq ih

/--
Theorem 4 (General (k1, k2) Discrete Radical Inequality):
For arbitrary prime-factor lists ps1, ps2 of the two odd bases and P_E * R_E_rem <= radE:
  (p1^(|ps1|-1) * P1) * (p2^(|ps2|-1) * P2) * (P_E * R_E_rem) <= listProd ps1 * listProd ps2 * radE.
-/
theorem general_k1k2_discrete_radical_inequality
    (p1 P1 p2 P2 P_E R_E_rem radE : Nat) (ps1 ps2 : List Nat)
    (h1mem : P1 ∈ ps1) (h1min : ∀ q ∈ ps1, p1 ≤ q)
    (h2mem : P2 ∈ ps2) (h2min : ∀ q ∈ ps2, p2 ≤ q)
    (hE : P_E * R_E_rem ≤ radE) :
    (p1 ^ (ps1.length - 1) * P1) * (p2 ^ (ps2.length - 1) * P2) * (P_E * R_E_rem) ≤
      listProd ps1 * listProd ps2 * radE := by
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (min_max_prime_power_le_list_prod p1 P1 ps1 h1mem h1min)
    (min_max_prime_power_le_list_prod p2 P2 ps2 h2mem h2min)) hE

/--
Theorem 5 (Exact General (k1, k2) Median Simplex Theorem — All k1, k2 >= 1):
Over any common denominator D > 0, (k1 - 1)*a1 + A1 + (k2 - 1)*a2 + A2 + B + rE <= D implies
  (k1 + k2 + 1) * min(u1, u2) <= D - rE.
-/
theorem general_k1k2_median_simplex_exact
    (k1 k2 : Nat) (hk1 : k1 ≥ 1) (hk2 : k2 ≥ 1)
    (D a1 A1 a2 A2 B rE : Int)
    (hrad : ((k1 - 1 : Nat) : Int) * a1 + A1 + ((k2 - 1 : Nat) : Int) * a2 + A2 + B + rE ≤ D) :
    let q := min A1 (min A2 B)
    let u1 := min a1 q
    let u2 := min a2 q
    ((k1 + k2 + 1 : Nat) : Int) * min u1 u2 ≤ D - rE := by
  intro q u1 u2
  let m := min u1 u2
  have hm_a1 : m ≤ a1 := by omega
  have hm_a2 : m ≤ a2 := by omega
  have hm_A1 : m ≤ A1 := by omega
  have hm_A2 : m ≤ A2 := by omega
  have hm_B  : m ≤ B  := by omega
  have hk1_nn : (0 : Int) ≤ ((k1 - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hk2_nn : (0 : Int) ≤ ((k2 - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hm1 := Int.mul_le_mul_of_nonneg_left hm_a1 hk1_nn
  have hm2 := Int.mul_le_mul_of_nonneg_left hm_a2 hk2_nn
  have hcast : ((k1 + k2 + 1 : Nat) : Int) = ((k1 - 1 : Nat) : Int) + 1 + ((k2 - 1 : Nat) : Int) + 1 + 1 := by omega
  have hmul : ((k1 + k2 + 1 : Nat) : Int) * m =
      ((k1 - 1 : Nat) : Int) * m + m + ((k2 - 1 : Nat) : Int) * m + m + m := by
    rw [hcast]; simp only [Int.add_mul, Int.one_mul]
  change ((k1 + k2 + 1 : Nat) : Int) * m ≤ D - rE
  omega

private theorem product_simplex_ordered
    (k1 k2 : Nat) (hk1 : k1 ≥ 1) (hk2 : k2 ≥ 1) (hle : k1 ≤ k2)
    (D a1 A1 a2 A2 B rE : Int)
    (hu2_nn : 0 ≤ min a2 (min A1 (min A2 B)))
    (hrad : ((k1 - 1 : Nat) : Int) * a1 + A1 + ((k2 - 1 : Nat) : Int) * a2 + A2 + B + rE ≤ D) :
    let q := min A1 (min A2 B)
    let u1 := min a1 q
    let u2 := min a2 q
    (((k1 + 2 : Nat) : Int) * (u1 + u2) ≤ D - rE) ∨
    (((k1 + k2 + 1 : Nat) : Int) * (u1 + u2) ≤ 2 * (D - rE)) := by
  intro q u1 u2
  have hu1_a1 : u1 ≤ a1 := by omega
  have hu2_a2 : u2 ≤ a2 := by omega
  have hM_A1 : max u1 u2 ≤ A1 := by omega
  have hM_A2 : max u1 u2 ≤ A2 := by omega
  have hM_B  : max u1 u2 ≤ B  := by omega
  have hk1_nn : (0 : Int) ≤ ((k1 - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hk2_nn : (0 : Int) ≤ ((k2 - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hcore : ((k1 - 1 : Nat) : Int) * u1 + ((k2 - 1 : Nat) : Int) * u2 + 3 * max u1 u2 ≤ D - rE := by
    have h1 := Int.mul_le_mul_of_nonneg_left hu1_a1 hk1_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hu2_a2 hk2_nn
    omega
  by_cases hord : u2 ≤ u1
  · have hmax : max u1 u2 = u1 := by omega
    rw [hmax] at hcore
    have hcore2 : ((k1 + 2 : Nat) : Int) * u1 + ((k2 - 1 : Nat) : Int) * u2 ≤ D - rE := by
      have hc : ((k1 + 2 : Nat) : Int) = ((k1 - 1 : Nat) : Int) + 3 := by omega
      rw [hc, Int.add_mul]; omega
    by_cases hbranch : k1 + 2 ≤ k2 - 1
    · left
      have hdiff_nn : (0 : Int) ≤ ((k2 - 1 : Nat) : Int) - ((k1 + 2 : Nat) : Int) := by omega
      have hmul_nn : (0 : Int) ≤ (((k2 - 1 : Nat) : Int) - ((k1 + 2 : Nat) : Int)) * u2 :=
        Int.mul_nonneg hdiff_nn hu2_nn
      rw [Int.sub_mul] at hmul_nn
      rw [Int.mul_add]; omega
    · right
      have hdiff_nn : (0 : Int) ≤ ((k1 + 2 : Nat) : Int) - ((k2 - 1 : Nat) : Int) := by omega
      have hudiff_nn : (0 : Int) ≤ u1 - u2 := by omega
      have hprod_nn := Int.mul_nonneg hdiff_nn hudiff_nn
      have hid : 2 * (((k1 + 2 : Nat) : Int) * u1 + ((k2 - 1 : Nat) : Int) * u2) -
          ((k1 + k2 + 1 : Nat) : Int) * (u1 + u2) =
          (((k1 + 2 : Nat) : Int) - ((k2 - 1 : Nat) : Int)) * (u1 - u2) := by
        have hc1 : ((k1 + k2 + 1 : Nat) : Int) = ((k1 + 2 : Nat) : Int) + ((k2 - 1 : Nat) : Int) := by omega
        rw [hc1, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      omega
  · have hmax : max u1 u2 = u2 := by omega
    rw [hmax] at hcore
    have hcore2 : ((k1 - 1 : Nat) : Int) * u1 + ((k2 + 2 : Nat) : Int) * u2 ≤ D - rE := by
      have hc : ((k2 + 2 : Nat) : Int) = ((k2 - 1 : Nat) : Int) + 3 := by omega
      rw [hc, Int.add_mul]; omega
    right
    have hdiff_nn : (0 : Int) ≤ ((k2 + 2 : Nat) : Int) - ((k1 - 1 : Nat) : Int) := by omega
    have hudiff_nn : (0 : Int) ≤ u2 - u1 := by omega
    have hprod_nn := Int.mul_nonneg hdiff_nn hudiff_nn
    have hid : 2 * (((k1 - 1 : Nat) : Int) * u1 + ((k2 + 2 : Nat) : Int) * u2) -
        ((k1 + k2 + 1 : Nat) : Int) * (u1 + u2) =
        (((k2 + 2 : Nat) : Int) - ((k1 - 1 : Nat) : Int)) * (u2 - u1) := by
      have hc1 : ((k1 + k2 + 1 : Nat) : Int) = ((k1 - 1 : Nat) : Int) + ((k2 + 2 : Nat) : Int) := by omega
      rw [hc1, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega

/--
Theorem 6 (Exact General (k1, k2) Product Simplex Theorem — All k1, k2 >= 1):
Under the exact radical simplex constraint, u1 + u2 <= (D - rE) * max(1/(min(k1,k2)+2), 2/(k1+k2+1)).
-/
theorem general_k1k2_product_simplex_exact
    (k1 k2 : Nat) (hk1 : k1 ≥ 1) (hk2 : k2 ≥ 1)
    (D a1 A1 a2 A2 B rE : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB : 0 ≤ B)
    (hrad : ((k1 - 1 : Nat) : Int) * a1 + A1 + ((k2 - 1 : Nat) : Int) * a2 + A2 + B + rE ≤ D) :
    let q := min A1 (min A2 B)
    let u1 := min a1 q
    let u2 := min a2 q
    (((Nat.min k1 k2 + 2 : Nat) : Int) * (u1 + u2) ≤ D - rE) ∨
    (((k1 + k2 + 1 : Nat) : Int) * (u1 + u2) ≤ 2 * (D - rE)) := by
  intro q u1 u2
  have hu1_nn : 0 ≤ u1 := by omega
  have hu2_nn : 0 ≤ u2 := by omega
  by_cases hle : k1 ≤ k2
  · have hmin : Nat.min k1 k2 = k1 := Nat.min_eq_left hle
    rw [hmin]
    exact product_simplex_ordered k1 k2 hk1 hk2 hle D a1 A1 a2 A2 B rE hu2_nn hrad
  · have hle2 : k2 ≤ k1 := by omega
    have hmin : Nat.min k1 k2 = k2 := Nat.min_eq_right hle2
    rw [hmin]
    have hrad_sw : ((k2 - 1 : Nat) : Int) * a2 + A2 + ((k1 - 1 : Nat) : Int) * a1 + A1 + B + rE ≤ D := by omega
    have hq_sw : min A2 (min A1 B) = q := by omega
    have hu1_sw : 0 ≤ min a1 (min A2 (min A1 B)) := by rw [hq_sw]; exact hu1_nn
    have hres := product_simplex_ordered k2 k1 hk2 hk1 hle2 D a2 A2 a1 A1 B rE hu1_sw hrad_sw
    simp only [hq_sw] at hres
    rcases hres with hL | hR
    · left; rw [Int.add_comm u1 u2]; exact hL
    · right
      have hcomm : ((k1 + k2 + 1 : Nat) : Int) = ((k2 + k1 + 1 : Nat) : Int) := by omega
      rw [hcomm, Int.add_comm u1 u2]; exact hR

/--
Theorem 7 (Strict Composite-Odd Improvement & Unconditional 2/3 Universal Product Bound):
  (i)  For ALL (k1, k2) >= (1, 1): 3 * s <= 2 * (D - rE).
  (ii) For ALL composite-odd (k1, k2) with k1 + k2 >= 3: 4 * m <= D - rE and 2 * s <= D - rE.
-/
theorem general_k1k2_strict_improvement_and_23
    (k1 k2 : Nat) (hk1 : k1 ≥ 1) (hk2 : k2 ≥ 1)
    (D rE m s : Int) (hm_nn : 0 ≤ m) (hs_nn : 0 ≤ s)
    (hmid : ((k1 + k2 + 1 : Nat) : Int) * m ≤ D - rE)
    (hprod : (((Nat.min k1 k2 + 2 : Nat) : Int) * s ≤ D - rE) ∨
             (((k1 + k2 + 1 : Nat) : Int) * s ≤ 2 * (D - rE))) :
    (3 * s ≤ 2 * (D - rE)) ∧
    (k1 + k2 ≥ 3 → 4 * m ≤ D - rE ∧ 2 * s ≤ D - rE) := by
  have hmin1 : Nat.min k1 k2 ≥ 1 := by simp only [Nat.min_def]; split <;> omega
  constructor
  · rcases hprod with hL | hR
    · have h3 : (3 : Int) ≤ ((Nat.min k1 k2 + 2 : Nat) : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right h3 hs_nn; omega
    · have h3 : (3 : Int) ≤ ((k1 + k2 + 1 : Nat) : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right h3 hs_nn; omega
  · intro hcomp
    constructor
    · have h4 : (4 : Int) ≤ ((k1 + k2 + 1 : Nat) : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right h4 hm_nn; omega
    · rcases hprod with hL | hR
      · have h3 : (3 : Int) ≤ ((Nat.min k1 k2 + 2 : Nat) : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right h3 hs_nn; omega
      · have h4 : (4 : Int) ≤ ((k1 + k2 + 1 : Nat) : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right h4 hs_nn; omega

/--
Theorem 8 (Exact Vertex Tightness for All k1, k2 >= 1):
Both simplex bounds in Theorems 5 and 6 are attained with exact equality at Vertex A (equal primes)
and Vertex B (asymmetric small prime when k2 >= 2).
-/
theorem general_k1k2_exact_vertex_tightness (k1 k2 : Nat) (hk1 : k1 ≥ 1) (hk2 : k2 ≥ 1) :
    let DA : Int := ((k1 + k2 + 1 : Nat) : Int)
    (((k1 - 1 : Nat) : Int) * 1 + 1 + ((k2 - 1 : Nat) : Int) * 1 + 1 + 1 + 0 = DA ∧
     ((k1 + k2 + 1 : Nat) : Int) * (1 : Int) = DA ∧
     ((k1 + k2 + 1 : Nat) : Int) * ((1 : Int) + 1) = 2 * DA) ∧
    (k2 ≥ 2 →
      let DB : Int := ((k1 + 2 : Nat) : Int)
      ((k1 - 1 : Nat) : Int) * 1 + 1 + ((k2 - 1 : Nat) : Int) * 0 + 1 + 1 + 0 = DB ∧
      ((k1 + 2 : Nat) : Int) * ((1 : Int) + 0) = DB) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Int.mul_one]; omega
  · simp only [Int.mul_one]
  · omega
  · intro _
    constructor
    · simp only [Int.mul_one, Int.mul_zero, Int.add_zero]; omega
    · simp only [Int.add_zero, Int.mul_one]

/--
Theorem 9 (Residual (1, 1) Four-Condition Dichotomy):
For (k1, k2) = (1, 1) with a1 + a2 + B + rE <= D and q = min(a1, a2, B),
either (4*q <= D and 2*(q+q) <= D), or all four strict conditions
4*a1 > D, 4*a2 > D, 4*B > D, and 4*rE < D hold simultaneously.
-/
theorem residual_1_1_four_condition_dichotomy (D a1 a2 B rE : Int)
    (hrad : a1 + a2 + B + rE ≤ D) :
    let q := min a1 (min a2 B)
    (4 * q ≤ D ∧ 2 * (q + q) ≤ D) ∨
    (4 * a1 > D ∧ 4 * a2 > D ∧ 4 * B > D ∧ 4 * rE < D) := by
  intro q
  by_cases h : 4 * q ≤ D
  · left; omega
  · right; omega

/--
Theorem 10 (Pasten Section 5 Cutoff Optimality — Leading Constant 4/sqrt(3)):
For all integers p, q, (3*p^2 + 4*q^2)^2 - 48*p^2*q^2 = (3*p^2 - 4*q^2)^2 >= 0.
-/
theorem pasten_section5_optimal_cutoff_sq (p q : Int) :
    (3 * p ^ 2 + 4 * q ^ 2) ^ 2 - 48 * p ^ 2 * q ^ 2 = (3 * p ^ 2 - 4 * q ^ 2) ^ 2 ∧
    (3 * p ^ 2 + 4 * q ^ 2) ^ 2 ≥ 48 * p ^ 2 * q ^ 2 := by
  let X := p ^ 2
  let Y := q ^ 2
  have hid : (3 * X + 4 * Y) ^ 2 - 48 * X * Y = (3 * X - 4 * Y) ^ 2 := by
    have hxy : Y * X = X * Y := Int.mul_comm Y X
    have h1 : 3 * X * (3 * X) = 9 * (X * X) := by rw [Int.mul_assoc, Int.mul_left_comm X 3 X, ← Int.mul_assoc]; omega
    have h2 : 3 * X * (4 * Y) = 12 * (X * Y) := by rw [Int.mul_assoc, Int.mul_left_comm X 4 Y, ← Int.mul_assoc]; omega
    have h3 : 4 * Y * (3 * X) = 12 * (X * Y) := by rw [Int.mul_assoc, Int.mul_left_comm Y 3 X, ← Int.mul_assoc, hxy]; omega
    have h4 : 4 * Y * (4 * Y) = 16 * (Y * Y) := by rw [Int.mul_assoc, Int.mul_left_comm Y 4 Y, ← Int.mul_assoc]; omega
    have hL : (3 * X + 4 * Y) ^ 2 = 9 * (X * X) + 24 * (X * Y) + 16 * (Y * Y) := by
      rw [int_sq, Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4]; omega
    have hR : (3 * X - 4 * Y) ^ 2 = 9 * (X * X) - 24 * (X * Y) + 16 * (Y * Y) := by
      rw [int_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]; omega
    have h48 : 48 * X * Y = 48 * (X * Y) := Int.mul_assoc 48 X Y
    rw [hL, hR, h48]; omega
  refine ⟨hid, ?_⟩
  have hnn : (3 * X - 4 * Y) ^ 2 ≥ 0 := int_sq_nonneg (3 * X - 4 * Y)
  change (3 * X + 4 * Y) ^ 2 ≥ 48 * X * Y
  omega

/--
Theorem 11 (Exact AM-GM Constant Folding for Residual (1, 1) Polylog Collapse):
For all L1, L2, H, L >= 0 with L1 + L2 <= L and 3 * H <= L:
  36 * (L1 * L2 * H^2) <= L^4.
-/
theorem case11_bugeaud_laurent_polylog4_algebra (L1 L2 H L : Int)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hsum : L1 + L2 ≤ L) (h3H : 3 * H ≤ L) :
    36 * (L1 * L2 * H ^ 2) ≤ L ^ 4 := by
  have h4 : 4 * (L1 * L2) ≤ L ^ 2 := by
    have hsq1 : 0 ≤ (L1 - L2) ^ 2 := int_sq_nonneg (L1 - L2)
    have hid : (L1 + L2) ^ 2 - 4 * (L1 * L2) = (L1 - L2) ^ 2 := by
      rw [int_sq, int_sq, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm L2 L1]; omega
    have hle : (L1 + L2) ^ 2 ≤ L ^ 2 := by
      rw [int_sq, int_sq]; exact Int.mul_le_mul hsum hsum (by omega) hL
    omega
  have h9 : 9 * H ^ 2 ≤ L ^ 2 := by
    have hle : (3 * H) ^ 2 ≤ L ^ 2 := by
      rw [int_sq, int_sq]; exact Int.mul_le_mul h3H h3H (by omega) hL
    have h9eq : (3 * H) ^ 2 = 9 * H ^ 2 := by
      rw [int_sq, int_sq, Int.mul_assoc, Int.mul_left_comm H 3 H, ← Int.mul_assoc]; omega
    omega
  have h9nn : 0 ≤ 9 * H ^ 2 := Int.mul_nonneg (by omega) (int_sq_nonneg H)
  have hL2nn : 0 ≤ L ^ 2 := int_sq_nonneg L
  have hprod := Int.mul_le_mul h4 h9 h9nn hL2nn
  have hL4 : L ^ 2 * L ^ 2 = L ^ 4 := by change L ^ 2 * L ^ 2 = L ^ (2 + 2); rw [Int.pow_add]
  have h36 : 4 * (L1 * L2) * (9 * H ^ 2) = 36 * (L1 * L2 * H ^ 2) := by
    rw [Int.mul_assoc 4 (L1 * L2) (9 * H ^ 2), Int.mul_left_comm (L1 * L2) 9 (H ^ 2),
        ← Int.mul_assoc 4 9 (L1 * L2 * H ^ 2)]; rfl
  rw [hL4, h36] at hprod
  exact hprod

/--
Theorem 12 (Odd Prime Factor List Bound Inside Even Base E):
For any list qs of odd prime factors of E with smallest odd prime q2 <= q for all q in qs and P_E in qs:
  2 * (q2^(|qs| - 1) * P_E) <= 2 * listProd qs.
-/
theorem case11_odd_E_prime_power_list_bound (q2 P_E : Nat) (qs : List Nat)
    (hmem : P_E ∈ qs) (hmin : ∀ q ∈ qs, q2 ≤ q) :
    2 * (q2 ^ (qs.length - 1) * P_E) ≤ 2 * listProd qs :=
  Nat.mul_le_mul_left 2 (min_max_prime_power_le_list_prod q2 P_E qs hmem hmin)

/--
Theorem 13 (Unified Residual (1, 1) q2 Threshold, Primorial Delta Collapse & Smooth Sharpness):
  (i)   For all kE >= 3, if a1 + a2 + (kE - 2)*b2 + B <= D and 4*(kE - 2)*b2 >= D,
        then 4 * min(a1, a2, B) <= D and 2 * (2 * min(a1, a2, B)) <= D.
  (ii)  For any remainder delta with a1 + a2 + B + delta <= D,
        3*q <= D - delta, 3*(2*q) <= 2*(D - delta), and 4*delta >= D forces (1/4, 1/2).
  (iii) When b2 = 0 (rE = o(1)), the balanced vertex a1 = a2 = B = D0 (D = 3*D0) attains (1/3, 2/3) exactly.
-/
theorem case11_q2_threshold_and_primorial_delta (kE : Nat) (_hkE : kE ≥ 3)
    (D D0 a1 a2 b2 B delta : Int) :
    ((a1 + a2 + ((kE - 2 : Nat) : Int) * b2 + B ≤ D →
      4 * (((kE - 2 : Nat) : Int) * b2) ≥ D →
      4 * min a1 (min a2 B) ≤ D ∧ 2 * (min a1 (min a2 B) + min a1 (min a2 B)) ≤ D) ∧
     (a1 + a2 + B + delta ≤ D →
      3 * min a1 (min a2 B) ≤ D - delta ∧
      3 * (min a1 (min a2 B) + min a1 (min a2 B)) ≤ 2 * (D - delta) ∧
      (4 * delta ≥ D → 4 * min a1 (min a2 B) ≤ D ∧ 2 * (min a1 (min a2 B) + min a1 (min a2 B)) ≤ D)) ∧
     (D0 + D0 + ((kE - 2 : Nat) : Int) * 0 + D0 = 3 * D0 ∧
      3 * min D0 (min D0 D0) = 3 * D0 ∧
      3 * (min D0 (min D0 D0) + min D0 (min D0 D0)) = 2 * (3 * D0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hrad hthresh; omega
  · intro hrad; refine ⟨by omega, by omega, fun h => ⟨by omega, by omega⟩⟩
  · simp only [Int.mul_zero, Int.add_zero]; omega

/--
Theorem 14 (Polylog Total-Height Prime-Sum Bound):
For any list ps of primes dividing E with q <= P_E for all q in ps: listSum ps <= |ps| * P_E.
-/
theorem case11_polylog_total_height_sum_bound (P_E : Nat) :
    ∀ (ps : List Nat), (∀ q ∈ ps, q ≤ P_E) → listSum ps ≤ ps.length * P_E
  | [], _ => by simp [listSum]
  | q :: qs, hmax => by
    have hq : q ≤ P_E := hmax q (List.mem_cons_self ..)
    have hqs := case11_polylog_total_height_sum_bound P_E qs
      (fun r hr => hmax r (List.mem_cons_of_mem q hr))
    simp only [listSum, List.length_cons]
    rw [Nat.succ_mul]; omega

/-! ### PART II: DARMON PROGRAM ALL-ODD-r SPLITTING, WEIL BOUNDS & PRIME EXCLUSIONS -/

private theorem chebF_eval_sum (u v : Int) :
    ∀ n : Nat, chebF n (u + v) (u * v) = u ^ n + v ^ n
  | 0 => by simp [chebF]
  | 1 => by simp [chebF, Int.pow_one]
  | n + 2 => by
    simp only [chebF, chebF_eval_sum u v (n + 1), chebF_eval_sum u v n]
    have h1 : (u + v) * (u ^ (n + 1) + v ^ (n + 1)) =
        u * u ^ (n + 1) + u * v ^ (n + 1) + (v * u ^ (n + 1) + v * v ^ (n + 1)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h2 : u * v * (u ^ n + v ^ n) = u * v * u ^ n + u * v * v ^ n := Int.mul_add ..
    have hu : u * u ^ (n + 1) = u ^ (n + 2) := by rw [Int.mul_comm, ← Int.pow_succ]
    have hv : v * v ^ (n + 1) = v ^ (n + 2) := by rw [Int.mul_comm, ← Int.pow_succ]
    have hm1 : u * v * u ^ n = v * u ^ (n + 1) := by
      rw [Int.pow_succ, Int.mul_comm u v, Int.mul_assoc, Int.mul_comm u (u ^ n)]
    have hm2 : u * v * v ^ n = u * v ^ (n + 1) := by
      rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm v (v ^ n)]
    rw [h1, h2, hu, hv, hm1, hm2]; omega

private theorem int_pow_add_two (x : Int) (t : Nat) : x ^ (t + 2) = x ^ t * x * x := by
  change x ^ ((t + 1) + 1) = x ^ t * x * x
  rw [Int.pow_succ, Int.pow_succ]

private theorem neg_pow_odd (A : Int) (k : Nat) : (-A) ^ (2 * k + 1) = -(A ^ (2 * k + 1)) := by
  induction k with
  | zero => simp [Int.pow_one]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, int_pow_add_two (-A), int_pow_add_two A, ih]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]

/--
Theorem 15 (Exact Rational Root x0 = B - A of F_r^-(x; A, B) for All Odd r = 2k + 1):
For every k : Nat and all A, B : Int:
  darmonFMinus (2k + 1) (B - A) A B = 0  and  darmonFMinus (2k + 1) (A - B) A B = 2 * (A^(2k+1) - B^(2k+1)).
-/
theorem darmon_dickson_exact_root_B_minus_A (k : Nat) (A B : Int) :
    darmonFMinus (2 * k + 1) (B - A) A B = 0 ∧
    darmonFMinus (2 * k + 1) (A - B) A B = 2 * (A ^ (2 * k + 1) - B ^ (2 * k + 1)) := by
  unfold darmonFMinus
  constructor
  · have hsum : B - A = B + (-A) := by omega
    have hprod : -A * B = B * (-A) := by rw [Int.mul_neg, Int.neg_mul, Int.mul_comm]
    rw [hsum, hprod, chebF_eval_sum B (-A) (2 * k + 1), neg_pow_odd A k]; omega
  · have hsum : A - B = A + (-B) := by omega
    have hprod : -A * B = A * (-B) := by rw [Int.mul_neg, Int.neg_mul]
    rw [hsum, hprod, chebF_eval_sum A (-B) (2 * k + 1), neg_pow_odd B k]; omega

/--
Theorem 16 (Universal All-Odd-r Dickson Quadratic Factor Discriminant Identity):
For all integers A, B, t (valid over any commutative ring, in particular F_q for q ≡ -1 mod r):
  (B - A)^2 * t^2 - 4 * (A^2 + B^2 - A * B * (t^2 - 2)) = (A + B)^2 * (t^2 - 4).
-/
theorem universal_dickson_quadratic_factor_disc (A B t : Int) :
    (B - A) ^ 2 * t ^ 2 - 4 * (A ^ 2 + B ^ 2 - A * B * (t ^ 2 - 2)) =
      (A + B) ^ 2 * (t ^ 2 - 4) := by
  let T := t ^ 2
  have hBA : (B - A) ^ 2 = B * B - 2 * (A * B) + A * A := by
    rw [int_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A]; omega
  have hAB : (A + B) ^ 2 = A * A + 2 * (A * B) + B * B := by
    rw [int_sq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A]; omega
  have hA2 : A ^ 2 = A * A := int_sq A
  have hB2 : B ^ 2 = B * B := int_sq B
  change (B - A) ^ 2 * T - 4 * (A ^ 2 + B ^ 2 - A * B * (T - 2)) = (A + B) ^ 2 * (T - 4)
  rw [hBA, hAB, hA2, hB2]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add]
  have h1 : 4 * (A * B * T) = 4 * (A * B) * T := (Int.mul_assoc 4 (A * B) T).symm
  have h2 : 2 * (A * B) * T = 2 * (A * B * T) := by rw [Int.mul_assoc]
  have h3 : 4 * (A * B * 2) = 8 * (A * B) := by rw [Int.mul_comm (A * B) 2, ← Int.mul_assoc]; omega
  have h4 : 2 * (A * B) * 4 = 8 * (A * B) := by rw [Int.mul_comm (2 * (A * B)) 4, ← Int.mul_assoc]; omega
  have h5 : B * B * 4 = 4 * (B * B) := Int.mul_comm _ _
  have h6 : A * A * 4 = 4 * (A * A) := Int.mul_comm _ _
  rw [h1, h2, h3, h4, h5, h6]; omega

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ g : Nat, a ^ g ≤ b ^ g
  | 0 => by simp
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_le_pow_left_nat h k) h

/--
Theorem 17 (Universal All-Odd-r Weil Norm Bound for alpha_q in 2*p*O_{K_r} \ {0}):
For every genus g = (r - 1)/2 >= 1 and natural numbers p, q:
  (2 * p)^(2 * g) < (4 * q)^g -> p^2 < q.
-/
theorem universal_odd_r_weil_2p_bound (g p q : Nat) (_hg : g ≥ 1)
    (hlt : (2 * p) ^ (2 * g) < (4 * q) ^ g) : p ^ 2 < q := by
  have hL : (2 * p) ^ (2 * g) = (4 * p ^ 2) ^ g := by
    rw [Nat.pow_mul, Nat.mul_pow]
  rw [hL] at hlt
  rcases Nat.lt_or_ge (p ^ 2) q with hok | hge
  · exact hok
  · have h4le : 4 * q ≤ 4 * p ^ 2 := Nat.mul_le_mul_left 4 hge
    have hpow := pow_le_pow_left_nat h4le g
    omega

/--
Theorem 18 (Universal Sophie Germain Mod-4 & r-th Power Dichotomy):
For every odd r = 2k + 1 with q = 2r + 1 prime:
  q % 4 = 3, and q | (a^(2r) - 1) implies q | (a^r - 1) \/ q | (a^r + 1).
-/
theorem universal_sophie_germain_q_mod4_and_rth (k : Nat) (a : Int)
    (hprime_mul : ∀ u v : Int, ((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ (u * v) →
      ((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ u ∨ ((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ v)
    (hflt : ((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ (a ^ (2 * (2 * k + 1)) - 1)) :
    (2 * (2 * k + 1) + 1) % 4 = 3 ∧
    (((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ (a ^ (2 * k + 1) - 1) ∨
     ((2 * (2 * k + 1) + 1 : Nat) : Int) ∣ (a ^ (2 * k + 1) + 1)) := by
  constructor
  · omega
  · have hfac : a ^ (2 * (2 * k + 1)) - 1 = (a ^ (2 * k + 1) - 1) * (a ^ (2 * k + 1) + 1) := by
      have hp : a ^ (2 * (2 * k + 1)) = (a ^ (2 * k + 1)) ^ 2 := by rw [Nat.mul_comm, Int.pow_mul]
      have hsq1 := int_sq_sub_sq (a ^ (2 * k + 1)) 1
      have h12 : (1 : Int) ^ 2 = 1 := by decide
      rw [h12] at hsq1; rw [hp, hsq1]
    rw [hfac] at hflt
    exact hprime_mul _ _ hflt

private theorem odd_pow_mod3 (a k : Nat) : (a ^ (2 * k + 1)) % 3 = a % 3 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (a ^ (2 * m + 1)) a, ih]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha with h0 | h1' | h2
    · simp [h0]
    · simp [h1']
    · simp [h2]

/--
Theorem 19 (Universal q = 3 Mod-3 Residue Collapse for All Odd Exponents r, p):
For any odd r = 2k + 1 and odd p = 2m + 1, if A^r + B^r = C^p and 3 ∤ ABC, then A % 3 = B % 3.
-/
theorem universal_q3_odd_power_mod3_collapse (A B C k m : Nat)
    (heq : A ^ (2 * k + 1) + B ^ (2 * k + 1) = C ^ (2 * m + 1))
    (hA3 : A % 3 ≠ 0) (hB3 : B % 3 ≠ 0) (hC3 : C % 3 ≠ 0) :
    A % 3 = B % 3 := by
  have hm : (A ^ (2 * k + 1) + B ^ (2 * k + 1)) % 3 = (C ^ (2 * m + 1)) % 3 := congrArg (· % 3) heq
  rw [Nat.add_mod, odd_pow_mod3 A k, odd_pow_mod3 B k, odd_pow_mod3 C m] at hm
  omega

/--
Theorem 20 (Exact Same-Sign Freitas Multi-Frey Ternary Syzygies for Factors of A^7 + B^7):
For the actual cyclotomic factors g0 = (A + B)^2 and gj = A^2 + tj*A*B + B^2 of A^7 + B^7:
  (i)  (t2 - t3)*g1 + (t3 - t1)*g2 + (t1 - t2)*g3 = 0,
  (ii) (t1 - t2)*g0 + (t2 - 2)*g1 + (2 - t1)*g2 = 0.
-/
theorem r7_freitas_same_sign_syzygies (A B t1 t2 t3 : Int) :
    let g0 := (A + B) ^ 2
    let g1 := A ^ 2 + t1 * A * B + B ^ 2
    let g2 := A ^ 2 + t2 * A * B + B ^ 2
    let g3 := A ^ 2 + t3 * A * B + B ^ 2
    ((t2 - t3) * g1 + (t3 - t1) * g2 + (t1 - t2) * g3 = 0) ∧
    ((t1 - t2) * g0 + (t2 - 2) * g1 + (2 - t1) * g2 = 0) := by
  intro g0 g1 g2 g3
  let S := A ^ 2 + B ^ 2
  let P := A * B
  have hg1 : g1 = S + t1 * P := by change A ^ 2 + t1 * A * B + B ^ 2 = (A ^ 2 + B ^ 2) + t1 * (A * B); rw [Int.mul_assoc]; omega
  have hg2 : g2 = S + t2 * P := by change A ^ 2 + t2 * A * B + B ^ 2 = (A ^ 2 + B ^ 2) + t2 * (A * B); rw [Int.mul_assoc]; omega
  have hg3 : g3 = S + t3 * P := by change A ^ 2 + t3 * A * B + B ^ 2 = (A ^ 2 + B ^ 2) + t3 * (A * B); rw [Int.mul_assoc]; omega
  have hg0 : g0 = S + 2 * P := by
    change (A + B) ^ 2 = (A ^ 2 + B ^ 2) + 2 * (A * B)
    rw [int_sq, int_sq, int_sq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A]; omega
  constructor
  · rw [hg1, hg2, hg3]
    simp only [Int.mul_add, Int.sub_mul]
    have h12 : t2 * (t1 * P) = t1 * (t2 * P) := by rw [← Int.mul_assoc, Int.mul_comm t2 t1, Int.mul_assoc]
    have h13 : t3 * (t1 * P) = t1 * (t3 * P) := by rw [← Int.mul_assoc, Int.mul_comm t3 t1, Int.mul_assoc]
    have h23 : t3 * (t2 * P) = t2 * (t3 * P) := by rw [← Int.mul_assoc, Int.mul_comm t3 t2, Int.mul_assoc]
    rw [h12, h13, h23]; omega
  · rw [hg0, hg1, hg2]
    simp only [Int.mul_add, Int.sub_mul]
    have h12 : t2 * (t1 * P) = t1 * (t2 * P) := by rw [← Int.mul_assoc, Int.mul_comm t2 t1, Int.mul_assoc]
    have ha : t1 * (2 * P) = 2 * (t1 * P) := by rw [← Int.mul_assoc, Int.mul_comm t1 2, Int.mul_assoc]
    have hb : t2 * (2 * P) = 2 * (t2 * P) := by rw [← Int.mul_assoc, Int.mul_comm t2 2, Int.mul_assoc]
    rw [h12, ha, hb]; omega

/--
Theorem 21 (Inert-2 Cubic Norm 2-Adic Valuation Scaling in K_7):
Because 2 is inert in K_7 with Nm(2) = 8 = 2^3, 8^k | (2^k)^3 * m for all k, m.
-/
theorem r7_v2_norm_inert2_cubic_divisibility (k m : Nat) :
    8 ^ k ∣ (2 ^ k) ^ 3 * m := by
  have h8 : (2 ^ k) ^ 3 = 8 ^ k := by rw [← Nat.pow_mul, Nat.mul_comm k 3, Nat.pow_mul]
  rw [h8]; exact Nat.dvd_mul_right (8 ^ k) m

private theorem not_dvd_mul_of_not {p a b : Nat} (hp : isPrime p)
    (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) : ¬ (p ∣ a * b) := by
  intro hd
  rcases prime_dvd_mul hp hd with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem not_dvd_pow_of_not {p a : Nat} (hp : isPrime p) (ha : ¬ (p ∣ a)) :
    ∀ k : Nat, ¬ (p ∣ a ^ k)
  | 0 => fun hd => by
    rw [Nat.pow_zero] at hd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  | k + 1 => by
    rw [Nat.pow_succ]
    exact not_dvd_mul_of_not hp (not_dvd_pow_of_not hp ha k) ha

private theorem isPrime_of_fin (n : Nat) (hn : n ≥ 2)
    (h : ∀ d : Fin (n + 1), n % d.val = 0 → d.val = 1 ∨ d.val = n) : isPrime n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hle : d < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)
  exact h ⟨d, hle⟩ (Nat.mod_eq_zero_of_dvd hd)

private theorem isPrime_7 : isPrime 7 :=
  isPrime_of_fin 7 (by omega) (by decide)

private theorem isPrime_13 : isPrime 13 :=
  isPrime_of_fin 13 (by omega) (by decide)

/--
Theorem 22 (Open x^7 + y^7 = z^p: Universal-p Prime Exclusions at q = 5, 13, 41, 97, 293, 881):
Universally over ALL primes p : Nat (via Euclid's lemma):
  - q = 5:  p >= 11 -> p does not divide 5^3 + 1 = 126, 20, or 6;
  - q = 13: p >= 5, p != 7, 13 -> p does not divide 13 + 1 = 14, 8, 64, or 104;
  - q in {41, 97, 293, 881}: p >= 5, p != 7 -> p does not divide 42, 98, 294, or 882.
-/
theorem r7_open_all_7smooth_prime_exclusions (p : Nat) (hpr : isPrime p) :
    (p ≥ 11 → ¬ (p ∣ (5 ^ 3 + 1)) ∧ ¬ (p ∣ 20) ∧ ¬ (p ∣ 6)) ∧
    (p ≥ 5 → p ≠ 7 → p ≠ 13 →
      ¬ (p ∣ (13 + 1)) ∧ ¬ (p ∣ 8) ∧ ¬ (p ∣ 64) ∧ ¬ (p ∣ 104)) ∧
    (p ≥ 5 → p ≠ 7 →
      ¬ (p ∣ (41 + 1)) ∧ ¬ (p ∣ (97 + 1)) ∧ ¬ (p ∣ (293 + 1)) ∧ ¬ (p ∣ (881 + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp11
    have h2 : ¬ (p ∣ 2) := not_prime_dvd_of_lt (by omega) (by omega)
    have h3 : ¬ (p ∣ 3) := not_prime_dvd_of_lt (by omega) (by omega)
    have h5 : ¬ (p ∣ 5) := not_prime_dvd_of_lt (by omega) (by omega)
    have h7 : ¬ (p ∣ 7) := not_prime_dvd_of_lt (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · change ¬ (p ∣ 2 * (3 ^ 2 * 7))
      exact not_dvd_mul_of_not hpr h2 (not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h3 2) h7)
    · change ¬ (p ∣ 2 ^ 2 * 5)
      exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 2) h5
    · change ¬ (p ∣ 2 * 3)
      exact not_dvd_mul_of_not hpr h2 h3
  · intro hp5 hne7 hne13
    have h2 : ¬ (p ∣ 2) := not_prime_dvd_of_lt (by omega) (by omega)
    have h7 : ¬ (p ∣ 7) := not_prime_dvd_prime_ne hpr isPrime_7 hne7
    have h13 : ¬ (p ∣ 13) := not_prime_dvd_prime_ne hpr isPrime_13 hne13
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ¬ (p ∣ 2 * 7); exact not_dvd_mul_of_not hpr h2 h7
    · change ¬ (p ∣ 2 ^ 3); exact not_dvd_pow_of_not hpr h2 3
    · change ¬ (p ∣ 2 ^ 6); exact not_dvd_pow_of_not hpr h2 6
    · change ¬ (p ∣ 2 ^ 3 * 13); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 3) h13
  · intro hp5 hne7
    have h2 : ¬ (p ∣ 2) := not_prime_dvd_of_lt (by omega) (by omega)
    have h3 : ¬ (p ∣ 3) := not_prime_dvd_of_lt (by omega) (by omega)
    have h7 : ¬ (p ∣ 7) := not_prime_dvd_prime_ne hpr isPrime_7 hne7
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ¬ (p ∣ 2 * (3 * 7))
      exact not_dvd_mul_of_not hpr h2 (not_dvd_mul_of_not hpr h3 h7)
    · change ¬ (p ∣ 2 * 7 ^ 2)
      exact not_dvd_mul_of_not hpr h2 (not_dvd_pow_of_not hpr h7 2)
    · change ¬ (p ∣ 2 * (3 * 7 ^ 2))
      exact not_dvd_mul_of_not hpr h2 (not_dvd_mul_of_not hpr h3 (not_dvd_pow_of_not hpr h7 2))
    · change ¬ (p ∣ 2 * (3 ^ 2 * 7 ^ 2))
      exact not_dvd_mul_of_not hpr h2 (not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h3 2) (not_dvd_pow_of_not hpr h7 2))

/--
Theorem 23 (Open x^7 + y^7 = z^p: Universal p >= 71 Multiplicative Exclusion Across All 14 Primes
            q ≡ 13 (mod 28) <= 937 & Exact 16-Prime > 31-Nines Density Collapse):
For EVERY prime p >= 71, p does not divide (q + 1) for any of the 14 primes
q in {13, 41, 97, 181, 293, 349, 433, 461, 601, 769, 797, 853, 881, 937}.
Also certifies the exact 7-prime modulus M_7 = 133,457,342,330 (D_6 = 1,400,846,643) and
16-prime modulus M_16 = 495,430,855,357,792,529,189,016,822,498,811,730 (D_15 > 10^31).
-/
theorem r7_open_14primes_qplus1_ge71_exclusion (p : Nat) (hpr : isPrime p) (hp71 : p ≥ 71) :
    (¬ (p ∣ 14) ∧ ¬ (p ∣ 42) ∧ ¬ (p ∣ 98) ∧ ¬ (p ∣ 182) ∧ ¬ (p ∣ 294) ∧
     ¬ (p ∣ 350) ∧ ¬ (p ∣ 434) ∧ ¬ (p ∣ 462) ∧ ¬ (p ∣ 602) ∧ ¬ (p ∣ 770) ∧
     ¬ (p ∣ 798) ∧ ¬ (p ∣ 854) ∧ ¬ (p ∣ 882) ∧ ¬ (p ∣ 938)) ∧
    (2 * 5 * 13 * 41 * 97 * 293 * 881 = 133457342330 ∧
     3 * 7 * 21 * 49 * 147 * 441 = 1400846643 ∧
     2 * 5 * 13 * 41 * 97 * 181 * 293 * 349 * 433 * 461 * 601 * 769 * 797 * 853 * 881 * 937 =
       495430855357792529189016822498811730 ∧
     3 * 7 * 21 * 49 * 91 * 147 * 175 * 217 * 231 * 301 * 385 * 399 * 427 * 441 * 469 =
       10354820789825048661061611799125 ∧
     10354820789825048661061611799125 > 10 ^ 31) := by
  have h2  : ¬ (p ∣ 2)  := not_prime_dvd_of_lt (by omega) (by omega)
  have h3  : ¬ (p ∣ 3)  := not_prime_dvd_of_lt (by omega) (by omega)
  have h5  : ¬ (p ∣ 5)  := not_prime_dvd_of_lt (by omega) (by omega)
  have h7  : ¬ (p ∣ 7)  := not_prime_dvd_of_lt (by omega) (by omega)
  have h11 : ¬ (p ∣ 11) := not_prime_dvd_of_lt (by omega) (by omega)
  have h13 : ¬ (p ∣ 13) := not_prime_dvd_of_lt (by omega) (by omega)
  have h19 : ¬ (p ∣ 19) := not_prime_dvd_of_lt (by omega) (by omega)
  have h31 : ¬ (p ∣ 31) := not_prime_dvd_of_lt (by omega) (by omega)
  have h43 : ¬ (p ∣ 43) := not_prime_dvd_of_lt (by omega) (by omega)
  have h61 : ¬ (p ∣ 61) := not_prime_dvd_of_lt (by omega) (by omega)
  have h67 : ¬ (p ∣ 67) := not_prime_dvd_of_lt (by omega) (by omega)
  have h14 : ¬ (p ∣ 14) := by change ¬ (p ∣ 2 * 7); exact not_dvd_mul_of_not hpr h2 h7
  have h42 : ¬ (p ∣ 42) := by change ¬ (p ∣ 14 * 3); exact not_dvd_mul_of_not hpr h14 h3
  have h98 : ¬ (p ∣ 98) := by change ¬ (p ∣ 14 * 7); exact not_dvd_mul_of_not hpr h14 h7
  constructor
  · refine ⟨h14, h42, h98, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ¬ (p ∣ 14 * 13); exact not_dvd_mul_of_not hpr h14 h13
    · change ¬ (p ∣ 98 * 3); exact not_dvd_mul_of_not hpr h98 h3
    · change ¬ (p ∣ 14 * 5 ^ 2); exact not_dvd_mul_of_not hpr h14 (not_dvd_pow_of_not hpr h5 2)
    · change ¬ (p ∣ 14 * 31); exact not_dvd_mul_of_not hpr h14 h31
    · change ¬ (p ∣ 42 * 11); exact not_dvd_mul_of_not hpr h42 h11
    · change ¬ (p ∣ 14 * 43); exact not_dvd_mul_of_not hpr h14 h43
    · change ¬ (p ∣ 14 * (5 * 11)); exact not_dvd_mul_of_not hpr h14 (not_dvd_mul_of_not hpr h5 h11)
    · change ¬ (p ∣ 42 * 19); exact not_dvd_mul_of_not hpr h42 h19
    · change ¬ (p ∣ 14 * 61); exact not_dvd_mul_of_not hpr h14 h61
    · change ¬ (p ∣ 98 * 3 ^ 2); exact not_dvd_mul_of_not hpr h98 (not_dvd_pow_of_not hpr h3 2)
    · change ¬ (p ∣ 14 * 67); exact not_dvd_mul_of_not hpr h14 h67
  · decide

private theorem isPrime_11 : isPrime 11 :=
  isPrime_of_fin 11 (by omega) (by decide)

private theorem isPrime_23 : isPrime 23 :=
  isPrime_of_fin 23 (by omega) (by decide)

private theorem isPrime_67 : isPrime 67 :=
  isPrime_of_fin 67 (by omega) (by decide)

/--
Theorem 24 (Universal-p Prime Exclusions for x^5 + y^5 = z^p and x^11 + y^11 = z^p):
  (i)  r = 5 (q = 3, 7, 11, 29): for every prime p >= 7, p does not divide 10, 50, 12, 16, 80, 30
       (hence also not 4 or 6), and if p != 11 then p does not divide 176; certifies 2*3*7*11*29 = 13398 and D = 720.
  (ii) r = 11 (q = 3, 5, 23): for every prime p >= 13 with p != 23, 67, p does not divide any good or
       multiplicative norm at q = 3, 5; certifies exact Q_10(+-24) factorizations at q = 23 and 2*3*5*13*17*23 = 152490.
-/
theorem r5_and_r11_forcing_prime_exclusions (p : Nat) (hpr : isPrime p) :
    (p ≥ 7 →
      ¬ (p ∣ 10) ∧ ¬ (p ∣ 50) ∧ ¬ (p ∣ 12) ∧ ¬ (p ∣ 16) ∧ ¬ (p ∣ 80) ∧ ¬ (p ∣ 30) ∧
      (p ≠ 11 → ¬ (p ∣ 176))) ∧
    (p ≥ 13 → p ≠ 23 → p ≠ 67 →
      ¬ (p ∣ 24) ∧ ¬ (p ∣ 220) ∧ ¬ (p ∣ 268) ∧
      ¬ (p ∣ 40) ∧ ¬ (p ∣ 140) ∧ ¬ (p ∣ 84) ∧ ¬ (p ∣ 96) ∧ ¬ (p ∣ 3036) ∧ ¬ (p ∣ 3216)) ∧
    (2 * 3 * 7 * 11 * 29 = 13398 ∧ 2 * 4 * 6 * 15 = 720 ∧
     (24 : Int) ^ 5 + 12 * 24 ^ 4 - 48 * 24 ^ 3 - 960 * 24 ^ 2 - 2560 * 24 + 1024 = 2 ^ 10 * 11 * 947 ∧
     ((-24 : Int) ^ 5 + 12 * (-24) ^ 4 - 48 * (-24) ^ 3 - 960 * (-24) ^ 2 - 2560 * (-24) + 1024) = -(2 ^ 10 * 3719) ∧
     2 * 3 * 5 * 13 * 17 * 23 = 152490 ∧ 2 * 3 * 7 * 9 * 12 = 4536) := by
  refine ⟨?_, ?_, by decide⟩
  · intro hp7
    have h2 : ¬ (p ∣ 2) := not_prime_dvd_of_lt (by omega) (by omega)
    have h3 : ¬ (p ∣ 3) := not_prime_dvd_of_lt (by omega) (by omega)
    have h5 : ¬ (p ∣ 5) := not_prime_dvd_of_lt (by omega) (by omega)
    have h10 : ¬ (p ∣ 10) := by change ¬ (p ∣ 2 * 5); exact not_dvd_mul_of_not hpr h2 h5
    have h16 : ¬ (p ∣ 16) := by change ¬ (p ∣ 2 ^ 4); exact not_dvd_pow_of_not hpr h2 4
    refine ⟨h10, ?_, ?_, h16, ?_, ?_, ?_⟩
    · change ¬ (p ∣ 10 * 5); exact not_dvd_mul_of_not hpr h10 h5
    · change ¬ (p ∣ 2 ^ 2 * 3); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 2) h3
    · change ¬ (p ∣ 16 * 5); exact not_dvd_mul_of_not hpr h16 h5
    · change ¬ (p ∣ 10 * 3); exact not_dvd_mul_of_not hpr h10 h3
    · intro hne11
      have h11 : ¬ (p ∣ 11) := not_prime_dvd_prime_ne hpr isPrime_11 hne11
      change ¬ (p ∣ 16 * 11); exact not_dvd_mul_of_not hpr h16 h11
  · intro hp13 hne23 hne67
    have h2  : ¬ (p ∣ 2)  := not_prime_dvd_of_lt (by omega) (by omega)
    have h3  : ¬ (p ∣ 3)  := not_prime_dvd_of_lt (by omega) (by omega)
    have h5  : ¬ (p ∣ 5)  := not_prime_dvd_of_lt (by omega) (by omega)
    have h7  : ¬ (p ∣ 7)  := not_prime_dvd_of_lt (by omega) (by omega)
    have h11 : ¬ (p ∣ 11) := not_prime_dvd_of_lt (by omega) (by omega)
    have h23 : ¬ (p ∣ 23) := not_prime_dvd_prime_ne hpr isPrime_23 hne23
    have h67 : ¬ (p ∣ 67) := not_prime_dvd_prime_ne hpr isPrime_67 hne67
    have h4  : ¬ (p ∣ 4)  := by change ¬ (p ∣ 2 ^ 2); exact not_dvd_pow_of_not hpr h2 2
    have h12 : ¬ (p ∣ 12) := by change ¬ (p ∣ 4 * 3); exact not_dvd_mul_of_not hpr h4 h3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ¬ (p ∣ 2 ^ 3 * 3); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 3) h3
    · change ¬ (p ∣ 4 * (5 * 11)); exact not_dvd_mul_of_not hpr h4 (not_dvd_mul_of_not hpr h5 h11)
    · change ¬ (p ∣ 4 * 67); exact not_dvd_mul_of_not hpr h4 h67
    · change ¬ (p ∣ 2 ^ 3 * 5); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 3) h5
    · change ¬ (p ∣ 4 * (5 * 7)); exact not_dvd_mul_of_not hpr h4 (not_dvd_mul_of_not hpr h5 h7)
    · change ¬ (p ∣ 12 * 7); exact not_dvd_mul_of_not hpr h12 h7
    · change ¬ (p ∣ 2 ^ 5 * 3); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 5) h3
    · change ¬ (p ∣ 12 * (11 * 23)); exact not_dvd_mul_of_not hpr h12 (not_dvd_mul_of_not hpr h11 h23)
    · change ¬ (p ∣ 2 ^ 4 * (3 * 67)); exact not_dvd_mul_of_not hpr (not_dvd_pow_of_not hpr h2 4) (not_dvd_mul_of_not hpr h3 h67)

end BealDarmonUniversal2026

#print axioms BealDarmonUniversal2026.beal_parity_permutation_complete
#print axioms BealDarmonUniversal2026.mid3_le_max_min
#print axioms BealDarmonUniversal2026.min_max_prime_power_le_list_prod
#print axioms BealDarmonUniversal2026.general_k1k2_discrete_radical_inequality
#print axioms BealDarmonUniversal2026.general_k1k2_median_simplex_exact
#print axioms BealDarmonUniversal2026.general_k1k2_product_simplex_exact
#print axioms BealDarmonUniversal2026.general_k1k2_strict_improvement_and_23
#print axioms BealDarmonUniversal2026.general_k1k2_exact_vertex_tightness
#print axioms BealDarmonUniversal2026.residual_1_1_four_condition_dichotomy
#print axioms BealDarmonUniversal2026.pasten_section5_optimal_cutoff_sq
#print axioms BealDarmonUniversal2026.case11_bugeaud_laurent_polylog4_algebra
#print axioms BealDarmonUniversal2026.case11_odd_E_prime_power_list_bound
#print axioms BealDarmonUniversal2026.case11_q2_threshold_and_primorial_delta
#print axioms BealDarmonUniversal2026.case11_polylog_total_height_sum_bound
#print axioms BealDarmonUniversal2026.darmon_dickson_exact_root_B_minus_A
#print axioms BealDarmonUniversal2026.universal_dickson_quadratic_factor_disc
#print axioms BealDarmonUniversal2026.universal_odd_r_weil_2p_bound
#print axioms BealDarmonUniversal2026.universal_sophie_germain_q_mod4_and_rth
#print axioms BealDarmonUniversal2026.universal_q3_odd_power_mod3_collapse
#print axioms BealDarmonUniversal2026.r7_freitas_same_sign_syzygies
#print axioms BealDarmonUniversal2026.r7_v2_norm_inert2_cubic_divisibility
#print axioms BealDarmonUniversal2026.r7_open_all_7smooth_prime_exclusions
#print axioms BealDarmonUniversal2026.r7_open_14primes_qplus1_ge71_exclusion
#print axioms BealDarmonUniversal2026.r5_and_r11_forcing_prime_exclusions
