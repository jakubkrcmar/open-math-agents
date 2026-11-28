import OMAReductions.R_Erdos1052_erdos_1052_R2

/- Fork staging. This intermediate reduction tests lemmas for a fixed-core certificate. The complete paper exclusion of this core is due to @ubuwaits. -/


/-! The fixed square (19^2*181^2 : ℕ) 19²·181² in R2.H2. The three source and
multiplicity lemmas are taken from @adammcarter's accepted R1.H2.R1.H1.R1.
Small exponent witnesses are the trial-division paths in c19fixed/verify.py. -/

namespace Core19181

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

private theorem odd_product (T : Finset ℕ) (ho : ∀ p ∈ T, Odd p) :
    Odd (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp]
    exact (ho p (Finset.mem_insert_self p T)).mul
      (ih (fun q hq => ho q (Finset.mem_insert_of_mem hq)))



private theorem core_support (p : ℕ) (hp : p.Prime) (hd : p ∣ (19^2*181^2 : ℕ)) : p ∈ ({19,181} : Finset ℕ) := by
  rcases hp.dvd_mul.mp hd with hh | hh
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hh)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hh))))

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2^a+1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4*(a/4)+2 by omega, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow] <;> decide

/-- The two (19^2*181^2 : ℕ) components force 16381 and then 8191. They and their
successors consume sixteen powers of two, independently of the seed exponent. -/
theorem min_exponent {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) : 15 ≤ a := by
  obtain ⟨shift, _, _, _, _, _, seed, _⟩ := facts hp core_support E
  have h16 := seed 16381 (by norm_num) (by decide) (by decide) (by decide)
  have h8 := shift 8191 (by norm_num) (by decide) (by decide) 16381 h16 (by decide)
  have hF : ({8191,16381} : Finset ℕ) ⊆ S := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact h8
    · exact h16
  have hd : (∏ p ∈ ({8191,16381} : Finset ℕ), (p+1)) ∣ ∏ p ∈ S, (p+1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hF
  have h16pow : 2^16 ∣ ((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ ({8191,16381} : Finset ℕ), (p+1)) := by decide
  have hi := (h16pow.trans (mul_dvd_mul_left ((1+19^2)*(1+181^2) : ℕ) hd)).mul_left (2^a+1)
  have he : (2^16 : ℕ) ∣ 2^(a+1)*((19^2*181^2 : ℕ)*∏ p ∈ S,p) := by
    rw [← Nat.mul_assoc, ← E, Nat.mul_assoc]
    exact hi
  have hodd := (show Odd (19^2*181^2 : ℕ) from Nat.odd_iff.mpr (by decide)).mul
    (odd_product S (fun p h => (hp p h).1.odd_of_ne_two (hp p h).2))
  have hpow : 2^16 ∣ (2:ℕ)^(a+1) :=
    (hodd.coprime_two_left.pow_left 16).dvd_of_dvd_mul_right he
  have hsize := Nat.le_of_dvd (Nat.two_pow_pos _) hpow
  by_contra! ha
  have hu : (2:ℕ)^(a+1) ≤ 32768 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a+1 ≤ 15 by omega)
  have hbad : (65536 : ℕ) ≤ 32768 := hsize.trans hu
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
/-- All the small exponents in the 2 modulo 4 branch are excluded from the
actual balance. The remaining search may use a single binary prefactor. -/
theorem large_exponent {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) (ha : a%4 = 2) : 64 ≤ a := by
  have hlow := min_exponent hp E
  obtain ⟨shift, seed, uniq, noShift, _, _, _, _⟩ := facts hp core_support E
  have hf := seed_five ha
  have h5 := seed 5 (by decide) (by decide) (by decide) hf
  have fromSeed (p : ℕ) (hpr : p.Prime) (h2 : p ≠ 2) (hout : p ∉ ({19,181} : Finset ℕ))
      (hd : p ∣ 2^a+1) : p ∈ S := seed p hpr h2 hout hd
  have bad5 (p : ℕ) (h : p ∈ S) (hd : 5 ∣ p+1) : False :=
    noShift 5 (by decide) (by decide) (by decide) hf p h hd
  have bad3 (p : ℕ) (h : p ∈ S) (hn : p ≠ 5) (hd : 3 ∣ p+1) : False :=
    hn (uniq 3 (by decide) (by decide) (by decide) p h 5 h5 hd (by decide))
  by_contra! hlt
  have hcases : a = 18 ∨ a = 22 ∨ a = 26 ∨ a = 30 ∨ a = 34 ∨ a = 38 ∨
      a = 42 ∨ a = 46 ∨ a = 50 ∨ a = 54 ∨ a = 58 ∨ a = 62 := by omega
  rcases hcases with ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha' | ha'
  · have h := fromSeed 109 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 397 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    have h := shift 199 (by decide) (by decide) (by decide) 397 h (by decide)
    exact bad5 199 h (by decide)
  · have h := fromSeed 53 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 53 h (by decide) (by decide)
  · have h := fromSeed 41 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 137 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 137 h (by decide) (by decide)
  · have h := fromSeed 229 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 229 h (by decide)
  · have h := fromSeed 29 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 29 h (by decide) (by decide)
  · have h := fromSeed 1013 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 1013 h (by decide) (by decide)
  · have h := fromSeed 41 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 109 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 107367629 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 107367629 h (by decide) (by decide)
  · have h := fromSeed 8681 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 8681 h (by decide) (by decide)

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-(19^2*181^2 : ℕ) work.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Direct interface for the R2.H2 arithmetic test. -/
theorem test_bound {a : ℕ} {S : Finset ℕ} (ha : a%4 = 2)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(19^2*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(19^2*181^2 : ℕ)).primeFactors, (1+q^(2^a*(19^2*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(19^2*181^2 : ℕ))) * ∏ p ∈ S,p) : 64 ≤ a := by
  have ha0 : 0 < a := by omega
  have h2 : 2 ∣ 2^a*(19^2*181^2 : ℕ) := (dvd_pow_self 2 ha0.ne').mul_right (19^2*181^2 : ℕ)
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hs : (∏ q ∈ (19^2*181^2 : ℕ).primeFactors, (1+q^(19^2*181^2 : ℕ).factorization q)) = ((1+19^2)*(1+181^2) : ℕ) := by decide +kernel
  rw [sigma_power_two_times ha0 (Nat.odd_iff.mpr (by decide)) (by decide), hs] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  apply large_exponent hps _ ha
  change (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S,p)
  rw [pow_succ]
  calc (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S, p) := E
    _ = _ := by ac_rfl

/-- An actual unitary perfect number with this odd powerful (19^2*181^2 : ℕ) and residue
of its two-adic exponent lies in the large-exponent range. -/
theorem unitary_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (19^2*181^2 : ℕ)) (ha : padicValNat 2 n % 4 = 2) :
    64 ≤ padicValNat 2 n := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  rw [Nat.factorization_def n Nat.prime_two] at hp E
  exact test_bound ha hp E

-- Rational normalization already used in the fixed-(19^2*181^2 : ℕ) mass calculation.
private theorem balance_ratio {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : ((2^a+1)*U) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (1 + 1/(2 : ℚ)^a) * ((U : ℚ)/c) * (∏ p ∈ S, (1+1/(p : ℚ))) = 2 := by
  have h : ((2 : ℚ)^a+1)*(U : ℚ)*(∏ p ∈ S, (1+(p : ℚ))) =
      2*((2 : ℚ)^a*(c : ℚ))*(∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hp : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hq : (∏ p ∈ S, (1+1/(p : ℚ))) =
      (∏ p ∈ S, (1+(p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp [hn] <;> ring
  rw [hq]
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha : (2 : ℚ)^a ≠ 0 := by positivity
  field_simp [hp.ne',hn,ha] <;> linear_combination h

/-- Residual consumers of a simple prime are unique. This supplies the
graph hypothesis of the reflection lemma for any state. -/
theorem node_unique {a : ℕ} {S F : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) :
    ∀ r ∈ S \ F, ∀ p ∈ S \ F, ∀ q ∈ S \ F, r ∣ p+1 → r ∣ q+1 → p=q := by
  obtain ⟨_,_,hu,_,_,_,_,_⟩ := facts hp core_support E
  intro r hr p hm q hn
  have hrS := (Finset.mem_sdiff.mp hr).1
  exact hu r (hp r hrS).1 (hp r hrS).2 (hout r hrS) p (Finset.mem_sdiff.mp hm).1 q (Finset.mem_sdiff.mp hn).1

/-- The factor W consumed by an arbitrary state has an upper bound that
depends on its finite known set F and the common cutoff 64, uniformly in a. -/
theorem node_index {a : ℕ} {S F : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) (ha : 64 ≤ a) (hf : F ⊆ S) :
    (2:ℚ) ≤ ((1+1/(2:ℚ)^64) * ((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) * ∏ p ∈ F, (1+1/(p:ℚ))) *
      ∏ p ∈ S \ F, (1+1/(p:ℚ)) := by
  have hbody : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (1+p)) =
      2*(2^a*(19^2*181^2 : ℕ))*(∏ p ∈ S,p) := by
    have hprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
      Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
    rw [hprod]
    calc (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S,p) := E
      _ = _ := by rw [pow_succ]; ac_rfl
  have hbal := balance_ratio (by decide : (19^2*181^2 : ℕ) ≠ 0) (fun p h => (hp p h).1.pos) hbody
  have hsmall := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^64)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have hpref : (1+1/(2:ℚ)^a)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) ≤ (1+1/(2:ℚ)^64)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) :=
    mul_le_mul_of_nonneg_right (add_le_add_left hsmall 1) (by positivity)
  have hprod : (0:ℚ) ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
  have hh := hbal.symm.le.trans (mul_le_mul_of_nonneg_right hpref hprod)
  rw [← Finset.prod_sdiff hf] at hh
  convert hh using 1 <;> ring

end Core19181


/-! Sound one-node inference rules for the fixed-core search. The path
lemmas are @adammcarter's Graham estimates used in R2.H2.R1 and
R1.H2.R1.H1.R1. The (fun q : ℕ => 2 / ((q:ℚ)-1)) inequality is the elementary finite-product
bound from the fixed-core (fun q : ℕ => 2 / ((q:ℚ)-1)) calculation. -/

namespace Core19181Reflection

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/-- A root has no unknown simple prime in its successor. -/


/-- For a proposed threshold it suffices to rule out smaller (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1). -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/-- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/-- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/-- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root (fun q : ℕ => 2 / ((q:ℚ)-1)). -/
theorem reject_node {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    {W M : ℚ} (hW : 0 ≤ W) (hbal : 2 ≤ W * ∏ p ∈ R, (1+1/(p:ℚ)))
    (hcost : (∑ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ M) (hM : M < 1)
    (checked : W < 2*(1-M)) : False := by
  have hmass (q : ℕ) (hq : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) : 0 ≤ (fun q : ℕ => 2 / ((q:ℚ)-1)) q := by
    have hh : (1:ℚ) < q := by exact_mod_cast (hp q (Finset.mem_filter.mp hq).1).1.one_lt
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)
  have hnprod : 0 ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hmass q hq])
  have hprod : (∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q))*(1-M) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost 1) hnprod).trans
      (product_times_gap ((fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) (fun q : ℕ => 2 / ((q:ℚ)-1)) hmass)
  have htwo := hbal.trans (mul_le_mul_of_nonneg_left (root_product hp uniq) hW)
  have h2 := mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hM.le)
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h2.trans (by simpa using mul_le_mul_of_nonneg_left hprod hW))) checked

end Core19181Reflection


/-! Odd-factor capacity in the fixed-core branch 19²·181².
The cancellation of the powers of two uses the prime-to-two part of a
successor as in @ubuwaits's accepted R2.H2.R3. The product bound below
tracks the remaining copies of all donors simultaneously. -/

namespace Core19181Capacity




/-- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/-- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/-- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd

/-- The update can also be expressed by exact natural division. -/
theorem take_root_div {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) ((D / (fun q : ℕ => ordCompl[2] (q+1)) q)*q) := by
  have hd := root_dvd hcap hR hq hroot
  exact take_root hcap hq (Nat.mul_div_cancel' hd).symm

/-- Assign each of these roots to donor p. The cardinality cannot exceed
the donor's available multiplicity, even if a root actually uses p twice. -/
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))

private theorem residual_odd_divisor (R : Finset ℕ) :
    (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ ∏ q ∈ R, (q+1) :=
  Finset.prod_dvd_prod_of_dvd (s := R) (fun q : ℕ => ordCompl[2] (q+1)) (fun q => q+1) (fun q _ => Nat.ordCompl_dvd (q+1) 2)

private theorem residual_odd_coprime (R : Finset ℕ) :
    (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime 2 :=
  Nat.coprime_prod_left_iff.mpr (fun q _ =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0))).symm)

/-- A donor outside the residual set cannot be replenished by any residual
prime. This bound applies to all its users, including non-roots. -/
theorem charge_card_external {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hout : p ∉ R)
    (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R) (hcharge : ∀ q ∈ T, p ∣ q+1) :
    T.card ≤ D.factorization p := by
  have hp2' : ¬ 2 ∣ p := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1))
      (fun q hq => Nat.dvd_ordCompl_of_dvd_not_dvd (hcharge q hq) hp2')
  have hcop : p.Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp (hR r hr)).mp h
    apply hout
    rwa [he]
  exact (hp.pow_dvd_iff_le_factorization hD).mp <|
    (Nat.Coprime.pow_left T.card hcop).dvd_of_dvd_mul_right
      ((hd.trans (Finset.prod_dvd_prod_of_subset T R (fun q : ℕ => ordCompl[2] (q+1)) hT)).trans hcap)

/-- This weaker initial bound needs no congruence assumption on a. -/
theorem capacity_of_balance {a K K' : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*K'*(∏ p ∈ S, (p+1)) = 2^(a+1)*K*(∏ p ∈ S, p)) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) S K := by
  have hd : (∏ q ∈ S, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ 2^(a+1)*(K*(∏ p ∈ S, p)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (residual_odd_divisor S).mul_left _
  exact ((residual_odd_coprime S).pow_right (a+1)).dvd_of_dvd_mul_left hd

/-- In this form the known abundance at a search node is 2^B/(5D). -/

/-- Cancel the known simple primes to initialise the exact state. -/
theorem initial_exact_of_known {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S) : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a 19 (19^2*181) (S \ ({3,5,8191,16381} : Finset ℕ)) := by
  let R := S \ ({3,5,8191,16381} : Finset ℕ)
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
    ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*(∏ p ∈ ({3,5,8191,16381} : Finset ℕ), (p+1))) =
    2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*(∏ p ∈ ({3,5,8191,16381} : Finset ℕ), p)) at E
  rw [show (∏ p ∈ ({3,5,8191,16381} : Finset ℕ), (p+1)) = 3220832256 by decide,
      show (∏ p ∈ ({3,5,8191,16381} : Finset ℕ), p) = 2012651565 by decide] at E
  change (2^a+1)*2^19*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*(19^2*181)*(∏ p ∈ R, p)
  nlinarith only [E]

theorem capacity_of_exact {a B D : ℕ} {R : Finset ℕ}
    (E : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a B D R) (h5 : 5 ∣ 2^a+1) : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D := by
  obtain ⟨k,hk⟩ := h5
  unfold (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) at E
  rw [hk] at E
  have eq : (k*2^B)*(∏ p ∈ R, (p+1)) = 2^(a+1)*(D*(∏ p ∈ R, p)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = 5*k*2^B*(∏ p ∈ R, (p+1)) := by ac_rfl
         _ = _ := E.trans (by ac_rfl)
  have hd : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ 2^(a+1)*(D*(∏ p ∈ R, p)) := by
    rw [← eq]
    exact (residual_odd_divisor R).mul_left _
  exact ((residual_odd_coprime R).pow_right (a+1)).dvd_of_dvd_mul_left hd

theorem initial_of_known {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p))
    (hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S) (h5 : 5 ∣ 2^a+1) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181) :=
  capacity_of_exact (initial_exact_of_known E hf) h5

/-- Debit exactly t, credit q and add b to the binary exponent. -/
theorem take_exact {a B D q t D' b : ℕ} {R : Finset ℕ}
    (E : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a B D R) (hq : q ∈ R) (ht : 0 < t)
    (hform : q+1 = 2^b*t) (hsplit : D=t*D') :
    (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a (B+b) (D'*q) (R.erase q) := by
  unfold (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) at E ⊢
  rw [← Finset.mul_prod_erase R (fun p => p+1) hq,
      ← Finset.mul_prod_erase R (fun p : ℕ => p) hq, hsplit, hform] at E
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [pow_add]
  calc
    _ = (2^a+1)*2^B*((2^b*t)*(∏ r ∈ R.erase q, (r+1))) := by ac_rfl
    _ = 5*2^(a+1)*(t*D')*(q*∏ r ∈ R.erase q, r) := E
    _ = _ := by ac_rfl

/-- The initial four known simple primes and both invariants follow
directly from the original perfect-number balance. -/
theorem initial {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (ha : a%4=2)
    (E : (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2)*(∏ p ∈ S, p)) :
    ({3,5,8191,16381} : Finset ℕ) ⊆ S ∧ (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181) ∧
    (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a 19 (19^2*181) (S \ ({3,5,8191,16381} : Finset ℕ)) := by
  have h5seed : 5 ∣ 2^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 5).mp
    push_cast
    rw [show a = 4*(a/4)+2 by omega, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide,
      one_pow] <;> decide
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬ q ∣ (19^2*181^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+19^2)*(1+181^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have step (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (19^2*181^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h5 := force 5 (by decide) (by decide) (by decide) ((h5seed.mul_right _).mul_right _)
  have h3 := step 5 3 h5 (by decide) (by decide) (by decide) (by decide)
  have h16 := force 16381 (by norm_num) (by decide) (by decide)
    (((show 16381 ∣ (1+19^2)*(1+181^2) by decide).mul_left (2^a+1)).mul_right _)
  have h8 := step 16381 8191 h16 (by norm_num) (by decide) (by decide) (by decide)
  have hf : ({3,5,8191,16381} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h8
    · exact h16
  exact ⟨hf, initial_of_known E hf h5seed, initial_exact_of_known E hf⟩

/-- If the simple prime 3 has already been removed and is absent from the
donors, all remaining primes are 1 modulo 3. -/
theorem residue_three {R : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (h3R : 3 ∉ R) (h3D : ¬3∣D) :
    ∀ q ∈ R, q%3=1 := by
  have no3 (q : ℕ) (hq : q ∈ R) : ¬3∣q := by
    intro hd
    apply h3R
    rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq)).mp hd]
  have h3prod : ¬3 ∣ (∏ r ∈ R, r) := by
    intro h
    obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact no3 r hr hd
  intro q hq
  have h0 := no3 q hq
  have h1 : ¬3∣q+1 := by
    intro hd
    have hi : 3 ∣ (fun q : ℕ => ordCompl[2] (q+1)) q := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide : ¬2∣3)
    exact (Nat.prime_three.dvd_mul.mp
      ((hi.trans (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (q+1)) hq)).trans hcap)).elim h3D h3prod
  omega

/-- The entire initial residue set satisfies the arithmetic screens used to
enumerate trial candidates; this predicate survives every deletion. -/
theorem initial_screen {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hn19 : 19 ∉ S) (hn181 : 181 ∉ S)
    (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (S \ ({3,5,8191,16381} : Finset ℕ)) (19^2*181)) :
    ∀ q ∈ S \ ({3,5,8191,16381} : Finset ℕ),
      7 ≤ q ∧ q%3=1 ∧ q≠19 ∧ q≠181 ∧ q≠8191 ∧ q≠16381 := by
  have h3R : 3 ∉ S \ ({3,5,8191,16381} : Finset ℕ) := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have hres := residue_three hcap (fun r hr => (hp r (Finset.mem_sdiff.mp hr).1).1) h3R (by decide)
  intro q hq
  obtain ⟨hS, hout⟩ := Finset.mem_sdiff.mp hq
  have hpr := (hp q hS).1
  have hmod := hres q hq
  have h2 := (hp q hS).2
  have hsmall : 7 ≤ q := by
    have hge := hpr.two_le
    obtain ⟨j,hj⟩ := hpr.odd_of_ne_two h2
    omega
  refine ⟨hsmall,hmod,fun h => hn19 (h ▸ hS),fun h => hn181 (h ▸ hS),?_,?_⟩
  · rintro rfl
    exact hout (by decide)
  · rintro rfl
    exact hout (by decide)

end Core19181Capacity


/-! Additive mass of pure roots in a fixed-core certificate node. The sum is
over distinct roots, and includes the endpoint `H` in the finite scan. -/

namespace Core19181MersenneTail

private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/-- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add_left (hi.trans hhalf) _
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/-- `E` enumerates a superset of the pure roots in the closed interval
`[N,H]`. Extra candidates, for instance pseudoprimes, may only increase
the mass if they are at least two. -/
theorem mersenne_interval_tail_of_cutoff (R E : Finset ℕ) {N H x : ℕ}
    (hx : 2 < x) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E)
    (cutoff : ∀ q ∈ R, H < q → x ≤ q + 1) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((x : ℚ) - 2) := by
  have hsub : R.filter (fun q => q ≤ H) ⊆ E := by
    intro q hq
    obtain ⟨hr, hhi⟩ := Finset.mem_filter.mp hq
    exact cover q hr (hN q hr) hhi
  have hsmall : ∑ q ∈ R.filter (fun q => q ≤ H), 2 / ((q : ℚ) - 1) ≤
      ∑ q ∈ E, 2 / ((q : ℚ) - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hE q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hlarge := mersenne_tail (R.filter (fun q => ¬q ≤ H)) hx
    (fun q hq => cutoff q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    (fun q hq => hp q (Finset.mem_filter.mp hq).1)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun q => q ≤ H)
    (fun q => 2 / ((q : ℚ) - 1))]
  exact add_le_add hsmall hlarge

/-- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
Only the lower bracket `2^j ≤ H+1` is needed for an upper bound. -/
theorem mersenne_interval_tail (R E : Finset ℕ) {N H j : ℕ}
    (hj : 1 ≤ j) (hprev : 2 ^ j ≤ H + 1) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((2 : ℚ) ^ (j + 1) - 2) := by
  have hx : 2 < 2 ^ (j + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcut : ∀ q ∈ R, H < q → 2 ^ (j + 1) ≤ q + 1 := by
    intro q hq hH
    obtain ⟨b, hb⟩ := hp q hq
    have hjb : j < b := by
      by_contra h
      have : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hb]
    exact Nat.pow_le_pow_right (by norm_num) hjb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mersenne_interval_tail_of_cutoff R E hx hN hp hE cover hcut

end Core19181MersenneTail


/-! The least deficiency margin among all 3,215 terminal certificates in
    the 6,429-state verification for the odd powerful core 19²·181².
    The five donor costs correspond to 155383, 24293339263, 8521164783583,
    15196015294717, and 2568441981419527. There are no unused core factors.
    This is the arithmetic statement for a single leaf of the complete tree. -/
namespace Core19181Certificate

theorem tightest_leaf_arithmetic :
    let A : ℚ := ((12554203470773361527671578846415332832204710888928069025792 : ℚ) / 6277101735386685184166808770307733517933273114551669770065)
    let M : ℚ := ((2 : ℚ) / 144115188075855871) +
      (2 / (5338919226834943 - 1 : ℚ)) +
      (2 / (30198175477621831 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ)) +
      (2 / (164380286810849793 - 1 : ℚ))
    0 ≤ M ∧ M < 1 ∧ (4 : ℚ) / 10^16 < 2 - A * (1 + 1/(2 : ℚ)^64) / (1 - M) := by
  norm_num

end Core19181Certificate

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ (19^2*181^2 : ℕ) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  let c := (19^2*181^2 : ℕ)
  {a : ℕ | (a % 4 ≠ 2 ∨ 64 ≤ a) ∧ (let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro general square c hc hpow
  by_cases eq : c = (19^2*181^2 : ℕ)
  · subst c
    apply square.subset
    intro a h
    have bound : a % 4 ≠ 2 ∨ 64 ≤ a := by
      by_cases ha : a % 4 = 2
      · obtain ⟨_, S, _, _, hp, E⟩ := h
        exact Or.inr (Core19181.test_bound ha hp E)
      · exact Or.inl ha
    exact ⟨bound, h⟩
  · exact general c hc hpow eq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7
