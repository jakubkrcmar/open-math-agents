import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Finite reduction for the unitary-perfect core problem. In section 10,
@ubuwaits proved that the core 19²·181² is impossible using Lean lemmas and
finite Python computations. This independent Lean verification proves the
soundness of the search and its Mersenne tail bound and checks its finite cases. -/


/- The fixed square core 19²·181² in R2.H2. The three source and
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

/- The two core components force 16381 and then 8191. They and their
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

-- The Lucas certificate for the a=58 witness is @adammcarter’s prime_107367629
-- from R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1. Its modular inequality helper
-- is from R1.H2.R1.H1.R1.
private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

set_option maxHeartbeats 4000000 in
private theorem prime_107367629 : Nat.Prime 107367629 := by
  refine lucas_primality 107367629 (3 : ZMod 107367629) ?_ (fun q hq hd => ?_)
  · rw [show 107367629 - 1 = 107367628 from by norm_num]
    reduce_mod_char
  · have e : 107367629 - 1 = [2 ^ 2, 29 ^ 1, 113 ^ 1, 8191 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 2 = 53683814 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 53683814 = ((107367628 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 29 = 3702332 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 3702332 = ((105270605 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 113 = 950156 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 950156 = ((85379517 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107367629 - 1) / 8191 = 13108 from by norm_num]
      have h2 : (3 : ZMod 107367629) ^ 13108 = ((97781882 : ℕ) : ZMod 107367629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
/- All the small exponents in the 2 modulo 4 branch are excluded from the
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
  · have h := fromSeed 107367629 prime_107367629 (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 107367629 h (by decide) (by decide)
  · have h := fromSeed 8681 (by decide +kernel) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 8681 h (by decide) (by decide)

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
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
/- Direct interface for the R2.H2 arithmetic test. -/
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
  rw [pow_succ (2:ℕ) a]
  calc (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S, p) := E
    _ = _ := by ac_rfl

/- An actual unitary perfect number with this odd powerful core and residue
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

-- Rational normalization already used in the fixed-core mass calculation.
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

/- Residual consumers of a simple prime are unique. This supplies the
graph hypothesis of the reflection lemma for any state. -/
theorem node_unique {a : ℕ} {S F : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : (fun (a : ℕ) (S : Finset ℕ) => (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) a S) :
    ∀ r ∈ S \ F, ∀ p ∈ S \ F, ∀ q ∈ S \ F, r ∣ p+1 → r ∣ q+1 → p=q := by
  obtain ⟨_,_,hu,_,_,_,_,_⟩ := facts hp core_support E
  intro r hr p hm q hn
  have hrS := (Finset.mem_sdiff.mp hr).1
  exact hu r (hp r hrS).1 (hp r hrS).2 (hout r hrS) p (Finset.mem_sdiff.mp hm).1 q (Finset.mem_sdiff.mp hn).1

/- The factor W consumed by an arbitrary state has an upper bound that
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
      _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl
  have hbal := balance_ratio (by decide : (19^2*181^2 : ℕ) ≠ 0) (fun p h => (hp p h).1.pos) hbody
  have hsmall := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^64)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have hpref : (1+1/(2:ℚ)^a)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) ≤ (1+1/(2:ℚ)^64)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hsmall) (by positivity)
  have hprod : (0:ℚ) ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
  have hh := hbal.symm.le.trans (mul_le_mul_of_nonneg_right hpref hprod)
  rw [← Finset.prod_sdiff hf] at hh
  exact hh.trans_eq (by ac_rfl)

end Core19181


/- Sound one-node inference rules for the fixed-core search. The path
lemmas are @adammcarter's Graham estimates used in R2.H2.R1 and
R1.H2.R1.H1.R1. The mass inequality is the elementary finite-product
bound from the fixed-core mass calculation. -/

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

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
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

/- All residual abundance is bounded by the canonical root weights. -/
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

/- Bound charged root masses using the number of available copies of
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

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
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


/- Odd-factor capacity in the fixed-core branch 19²·181².
The cancellation of the powers of two uses the prime-to-two part of a
successor as in @ubuwaits's accepted R2.H2.R3. The product bound below
tracks the remaining copies of all donors simultaneously. -/

namespace Core19181Capacity




/- The criterion holds for any collection of roots, including the full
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

/- Every true root is among the forms 2^b*d−1 with d dividing the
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

/- Reflect a present-root update when the enumeration has produced a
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

/- The update can also be expressed by exact natural division. -/
theorem take_root_div {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) ((D / (fun q : ℕ => ordCompl[2] (q+1)) q)*q) := by
  have hd := root_dvd hcap hR hq hroot
  exact take_root hcap hq (Nat.mul_div_cancel' hd).symm

/- Assign each of these roots to donor p. The cardinality cannot exceed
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

/- A donor outside the residual set cannot be replenished by any residual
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

/- This weaker initial bound needs no congruence assumption on a. -/
theorem capacity_of_balance {a K K' : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*K'*(∏ p ∈ S, (p+1)) = 2^(a+1)*K*(∏ p ∈ S, p)) :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) S K := by
  have hd : (∏ q ∈ S, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ 2^(a+1)*(K*(∏ p ∈ S, p)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (residual_odd_divisor S).mul_left _
  exact ((residual_odd_coprime S).pow_right (a+1)).dvd_of_dvd_mul_left hd

/- In this form the known abundance at a search node is 2^B/(5D). -/

/- Cancel the known simple primes to initialise the exact state. -/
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
  change (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p) at E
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

/- Debit exactly t, credit q and add b to the binary exponent. -/
theorem take_exact {a B D q t D' b : ℕ} {R : Finset ℕ}
    (E : (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a B D R) (hq : q ∈ R) (ht : 0 < t)
    (hform : q+1 = 2^b*t) (hsplit : D=t*D') :
    (fun (a B D : ℕ) (R : Finset ℕ) => (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p)) a (B+b) (D'*q) (R.erase q) := by
  change (2^a+1)*2^B*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*D*(∏ p ∈ R, p) at E
  change (2^a+1)*2^(B+b)*(∏ p ∈ R.erase q, (p+1)) =
    5*2^(a+1)*(D'*q)*(∏ p ∈ R.erase q, p)
  rw [← Finset.mul_prod_erase R (fun p => p+1) hq,
      ← Finset.mul_prod_erase R (fun p : ℕ => p) hq, hsplit, hform] at E
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [pow_add (2:ℕ) B b]
  calc
    _ = (2^a+1)*2^B*((2^b*t)*(∏ r ∈ R.erase q, (r+1))) := by ac_rfl
    _ = 5*2^(a+1)*(t*D')*(q*∏ r ∈ R.erase q, r) := E
    _ = _ := by ac_rfl

/- The initial four known simple primes and both invariants follow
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

/- If the simple prime 3 has already been removed and is absent from the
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

/- The entire initial residue set satisfies the arithmetic screens used to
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


/- Additive mass of pure roots in a fixed-core certificate node. The sum is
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

/- The cutoff `x` need not be a power of two. For an empty set the estimate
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
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/- `E` enumerates a superset of the pure roots in the closed interval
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

/- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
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


/- The least deficiency margin among all 3,215 terminal certificates in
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

/- The odd and four-divisible exponents for the fixed core 19²·181².
@ubuwaits proved both cases in section 10 of Erdős1052-core-bounds.txt.
The thirty-two small-prime masks below give an independent certificate. This
block follows the square-core, reflection, capacity and Mersenne-tail helpers. -/

namespace Core19181
namespace OtherResidues

-- Prime extraction from @adammcarter's accepted R1.H2.R1.H1.R1.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem masks : ∀ X ∈ ({7,13,31,37,61} : Finset ℕ).powerset,
    let donors : Finset ℕ := {19,181} ∪ X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q+1)
    let floorFor (d : ℕ) : ℕ :=
      if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487
    let cap (d : ℕ) : ℕ := if d=19 ∨ d=181 then 2 else 1
    let cost : ℚ := 2/126 + 4/1022 +
      ∑ d ∈ donors, (cap d : ℚ) * (2 / ((floorFor d : ℚ)-1))
    let weight : ℚ := (1+1/(2:ℚ)^15) * ((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ)) * (102/101) *
      ∏ p ∈ ({3,8191,16381} : Finset ℕ) ∪ X, (1+1/(p:ℚ))
    0 ≤ weight ∧ cost < 1 ∧ weight < 2*(1-cost) := by
  decide +kernel

private theorem donor_data : ∀ d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ),
    let bound : ℕ := if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487
    d.Prime ∧ 1 < bound ∧ bound ≤ 1447 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem screen : ∀ q : Fin 1447, 62 ≤ q.val → q.val % 3 = 1 → q.val.Prime →
    ∀ d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ), d ∣ q.val+1 →
      (if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487 : ℕ) ≤ q.val := by decide +kernel

private theorem min_donor {q d : ℕ} (hq : 62 ≤ q) (hr : q%3=1) (hp : q.Prime)
    (hd : d ∈ ({19,181} : Finset ℕ) ∪ ({7,13,31,37,61} : Finset ℕ)) (div : d ∣ q+1) :
    (if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
      else if d=31 then 247 else if d=37 then 73 else 487 : ℕ) ≤ q := by
  by_cases h : q < 1447
  · exact screen ⟨q,h⟩ hq hr hp d hd div
  · exact (donor_data d hd).2.2.trans (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem small_periods : ∀ p : Fin 101, p.val.Prime → p.val%3=2 → p.val≠2 →
    p.val≠17 → ∃ i : Fin 50, Odd i.val ∧ (16^(i.val):ℕ)%p.val=1 := by decide +kernel

private theorem seed_large {a p : ℕ} (ha : 4 ∣ a) (hp : p.Prime) (hr : p%3 = 2)
    (hp2 : p≠2) (hp17 : p≠17) (hd : p ∣ 2^a+1) : 101 ≤ p := by
  by_contra! hlt
  obtain ⟨i,hi,hper⟩ := small_periods ⟨p,hlt⟩ hp hr hp2 hp17
  rcases ha with ⟨m,rfl⟩
  rw [pow_mul] at hd
  change p ∣ 16^m+1 at hd
  have hneg := (ZMod.natCast_eq_zero_iff (16^m+1) p).mpr hd
  push_cast at hneg
  have hpow : (16:ZMod p)^m = -1 := eq_neg_of_add_eq_zero_left hneg
  have hper' : (16:ZMod p)^i.val = 1 := by
    have h := congrArg (fun t : ℕ => (t:ZMod p)) hper
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have heq : (1 : ZMod p) = -1 := calc
    _ = ((16:ZMod p)^i.val)^m := by rw [hper',one_pow]
    _ = ((16:ZMod p)^m)^i.val := by rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val m]
    _ = -1 := by rw [hpow,hi.neg_one_pow]
  have hzero : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination heq
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))

/-- After discarding either nothing or the single simple prime supplied by the
dyadic seed, 3 and the seed prime cannot divide any remaining successor. -/
private theorem remove_seed {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) (ha : Odd a ∨ 4 ∣ a) :
    ∃ I : Finset ℕ, I ⊆ S ∧ 3 ∈ S ∧ (∏ p ∈ I, (1+1/(p:ℚ))) ≤ 102/101 ∧
      (∀ p ∈ I, ∀ q ∈ S, ¬ p ∣ q+1) ∧ (∀ q ∈ S, q ∉ I → ¬ 3 ∣ q+1) := by
  obtain ⟨shift, seed, uniq, ex, _, square, _, _⟩ := Core19181.facts hp Core19181.core_support E
  rcases ha with ho | hf
  · have h3 : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n:=a) ho
    refine ⟨∅,Finset.empty_subset _,seed 3 (by decide) (by decide) (by decide) h3,by norm_num,by simp,?_⟩
    exact fun q hq _ => ex 3 (by decide) (by decide) (by decide) h3 q hq
  · have even := (by decide : 2 ∣ 4).trans hf
    have hm : (2^a+1)%3=2 := by
      obtain ⟨k,hk⟩ := even
      rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨p,hpr,hd,hres⟩ := exists_prime_mod3 _ hm
    have hpa : 0 < a := by have := Core19181.min_exponent hp E; omega
    have hnp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2^a := dvd_pow_self 2 hpa.ne'
      omega
    have hout : p ∉ ({19,181} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl) <;> norm_num at hres
    have hmem := seed p hpr hnp2 hout hd
    have h17 : p ≠ 17 := by
      rintro rfl
      exact square 3 (by decide) (by decide) (by decide) 17 hmem (by decide)
    have h101 := seed_large hf hpr hres hnp2 h17 hd
    have h3 : 3 ∣ p+1 := by omega
    refine ⟨{p},Finset.singleton_subset_iff.mpr hmem,
      shift 3 (by decide) (by decide) (by decide) p hmem h3,?_,?_,?_⟩
    · have hx : (101:ℚ) ≤ p := by exact_mod_cast h101
      have hz := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<101) hx
      simp only [Finset.prod_singleton]
      linarith
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact ex p hpr hnp2 hout hd
    · intro q hq hn hq3
      exact hn (Finset.mem_singleton.mpr (uniq 3 (by decide) (by decide) (by decide) q hq p hmem hq3 h3))

private theorem pure_sum (T : Finset ℕ) (hmin : ∀ q ∈ T, 62 ≤ q)
    (hp : ∀ q ∈ T, q.Prime) (hform : ∀ q ∈ T, ∃ b : ℕ, q+1=2^b) :
    (∑ q ∈ T, (2/((q:ℚ)-1))) ≤ 2/126 + 4/1022 := by
  have h := Core19181MersenneTail.mersenne_interval_tail T {127} (N:=62) (H:=1022) (j:=9)
    (by decide) (by decide) hmin hform (by decide) (by
      intro q hq hlo hhi
      obtain ⟨b,hb⟩ := hform q hq
      have h10 : b < 10 := by
        by_contra! hn
        have hpow : 1024 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hn
        omega
      have hqpr := hp q hq
      have heq : q=2^b-1 := by omega
      rw [heq] at hlo hhi hqpr ⊢
      exact (by decide +kernel : ∀ i : Fin 10, 62 ≤ 2^i.val-1 → 2^i.val-1 ≤ 1022 →
        (2^i.val-1).Prime → 2^i.val-1 ∈ ({127}:Finset ℕ)) ⟨b,h10⟩ hlo hhi hqpr)
  simpa only [Finset.sum_singleton] using h

private theorem full_index {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p≠2)
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)) : (2:ℚ) ≤
    (1+1/(2:ℚ)^15)*((((1+19^2)*(1+181^2) : ℕ):ℚ)/(19^2*181^2 : ℕ))*∏ q ∈ S, (1+1/(q:ℚ)) := by
  have he : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ q ∈ S, (1+q)) = 2*(2^a*(19^2*181^2 : ℕ))*(∏ q ∈ S, q) := by
    rw [show (∏ q ∈ S, (1+q)) = ∏ q ∈ S, (q+1) from Finset.prod_congr rfl (fun q _ => Nat.add_comm 1 q)]
    calc _ = _ := E
         _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl
  have h := Core19181.balance_ratio (by decide : (19^2*181^2 : ℕ)≠0) (fun p hm => (hp p hm).1.pos) he
  have hbin := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^15)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Core19181.min_exponent hp E))
  exact h.symm.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hbin) (by positivity))
    (Finset.prod_nonneg (fun _ _ => by positivity)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem excluded {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p))
    (ha : Odd a ∨ 4 ∣ a) : False := by
  let core : ℕ := (19^2*181^2 : ℕ)
  let coreSum : ℕ := ((1+19^2)*(1+181^2) : ℕ)
  let base : Finset ℕ := ({3,8191,16381} : Finset ℕ)
  let small : Finset ℕ := ({7,13,31,37,61} : Finset ℕ)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let mass (q : ℕ) : ℚ := 2 / ((q:ℚ)-1)
  let donors (X : Finset ℕ) : Finset ℕ := {19,181} ∪ X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q+1)
  let floorFor (d : ℕ) : ℕ :=
    if d=19 then 151 else if d=181 then 1447 else if d=7 then 97 else if d=13 then 103
    else if d=31 then 247 else if d=37 then 73 else 487
  let cap (d : ℕ) : ℕ := if d=19 ∨ d=181 then 2 else 1
  let totalCost (X : Finset ℕ) : ℚ :=
    2/126 + 4/1022 + ∑ d ∈ donors X, (cap d : ℚ) * mass (floorFor d)
  let abundance (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let W (X : Finset ℕ) : ℚ :=
    (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core)*(102/101)*∏ p ∈ base ∪ X, abundance p
  classical
  obtain ⟨shift, _, uniq, _, _, _, cseed, cfree⟩ := Core19181.facts hp Core19181.core_support E
  obtain ⟨I,hI,h3,hIf,banI,ban3⟩ := remove_seed hp E ha
  have h16 := cseed 16381 (by norm_num) (by decide) (by decide) (by decide)
  have h8 := shift 8191 (by norm_num) (by decide) (by decide) 16381 h16 (by decide)
  have hbase : base ⊆ S := by
    intro p hm
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  let X := small ∩ S
  have hXs : X ⊆ small := Finset.inter_subset_left
  have hXS : X ⊆ S := Finset.inter_subset_right
  let F := (base ∪ X) ∪ I
  let R := S \ F
  have hF : F ⊆ S := Finset.union_subset (Finset.union_subset hbase hXS) hI
  have hRS : R ⊆ S := Finset.sdiff_subset
  have absent {p : ℕ} (hm : p ∈ R) : p ∉ F := (Finset.mem_sdiff.mp hm).2
  have hnon {p : ℕ} (hm : p ∈ R) : ¬ 3 ∣ p+1 :=
    ban3 p (hRS hm) (fun hi => absent hm (Finset.mem_union_right _ hi))
  have hmod {p : ℕ} (hm : p ∈ R) : p%3=1 := by
    have hn : ¬ 3 ∣ p := by
      intro hd
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (hRS hm)).1).mp hd
      apply absent hm
      rw [← eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : 3 ∈ ({3,8191,16381} : Finset ℕ)))
    have := hnon hm
    omega
  have hmin {p : ℕ} (hm : p ∈ R) : 62 ≤ p := by
    by_contra! hlt
    have hc : p ∈ small ∨ p=19 ∨ p=43 :=
      (by decide +kernel : ∀ q : Fin 62, q.val.Prime → q.val%3=1 → q.val ∈ ({7,13,31,37,61} : Finset ℕ) ∨ q.val=19 ∨ q.val=43)
        ⟨p,hlt⟩ (hp p (hRS hm)).1 (hmod hm)
    rcases hc with hh | rfl | rfl
    · exact absent hm (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hh,hRS hm⟩)))
    · exact hout 19 (hRS hm) (by decide)
    · have h11 := shift 11 (by decide) (by decide) (by decide) 43 (hRS hm) (by decide)
      have hnI : 11 ∉ I := fun hi => banI 11 hi 43 (hRS hm) (by decide)
      exact ban3 11 h11 hnI (by decide)
  have rootR {q : ℕ} (hq : q ∈ roots R) : q ∈ R := (Finset.mem_filter.mp hq).1
  let M := (roots R).filter (fun q => oddPart q ≠ 1)
  let T := (roots R).filter (fun q => ¬ oddPart q ≠ 1)
  let label q := (oddPart q).minFac
  have hM : M ⊆ roots R := Finset.filter_subset _ _
  have hT : T ⊆ roots R := Finset.filter_subset _ _
  have div (q : ℕ) : label q ∣ q+1 := (Nat.minFac_dvd (oddPart q)).trans (Nat.ordCompl_dvd (q+1) 2)
  have lab (q : ℕ) (hq : q ∈ M) : label q ∈ donors X := by
    let p := label q
    have hqR := rootR (hM hq)
    have hpr : p.Prime := Nat.minFac_prime (Finset.mem_filter.mp hq).2
    have hp2 : p ≠ 2 := by
      intro he
      have hd : p ∣ oddPart q := Nat.minFac_dvd _
      rw [he] at hd
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1 ≠ 0) hd
    by_cases hz : p ∈ ({19,181}:Finset ℕ)
    · exact Finset.mem_union_left _ hz
    have hps := shift p hpr hp2 hz q (hRS hqR) (div q)
    have hpF : p ∈ F := by
      by_contra hn
      exact (Finset.mem_filter.mp (hM hq)).2 p (Finset.mem_sdiff.mpr ⟨hps,hn⟩) (div q)
    rcases Finset.mem_union.mp hpF with hb | hi
    · rcases Finset.mem_union.mp hb with hB | hX
      · simp only [base,Finset.mem_insert,Finset.mem_singleton] at hB
        have hd : p ∣ q+1 := div q
        rcases hB with heq | heq | heq
        · rw [heq] at hd
          exact (hnon hqR hd).elim
        · rw [heq] at hd
          have eql := uniq 8191 (by norm_num) (by decide) (by decide) q (hRS hqR) 16381 h16 hd (by decide)
          apply False.elim
          apply absent hqR
          rw [eql]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : 16381 ∈ ({3,8191,16381} : Finset ℕ)))
        · rw [heq] at hd
          exact (cfree 16381 (by norm_num) (by decide) (by decide) (by decide) q (hRS hqR) hd).elim
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX,?_⟩)
        intro r hr hdr
        have eq := uniq p hpr hp2 hz q (hRS hqR) r (hXS hr) (div q) hdr
        apply absent hqR
        rw [eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · exact (banI p hi q (hRS hqR) (div q)).elim
  have universe : donors X ⊆ ({19,181} : Finset ℕ) ∪ small := by
    intro p h
    rcases Finset.mem_union.mp h with hm | hm
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (hXs (Finset.mem_filter.mp hm).1)
  have hcapS : (∏ q ∈ S, oddPart q) ∣ core * ∏ q ∈ S, q := Core19181Capacity.capacity_of_balance E
  have count (p : ℕ) (hm : p ∈ donors X) : (M.filter (fun q => label q=p)).card ≤ cap p := by
    have hpr := (donor_data p (universe hm)).1
    by_cases hz : p=19 ∨ p=181
    · have hnot : p ∉ S := fun h => hout p h (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz)
      have hd := Core19181Capacity.charge_card_external hcapS (by decide : (19^2*181^2 : ℕ) ≠ 0) hpr
        (by rcases hz with rfl | rfl <;> decide) hnot (fun r h => (hp r h).1)
        (T:=M.filter (fun q => label q=p)) (fun _ h => hRS (rootR (hM (Finset.mem_filter.mp h).1)))
        (fun q h => (Finset.mem_filter.mp h).2 ▸ div q)
      have hval : core.factorization p = 2 := by
        rcases hz with rfl | rfl <;> dsimp only [core] <;> decide +kernel
      simpa only [cap,if_pos hz,hval] using hd
    · simp only [cap,if_neg hz]
      apply Finset.card_le_one.mpr
      intro q hq r hr
      have hdq : p ∣ q+1 := (Finset.mem_filter.mp hq).2 ▸ div q
      have hdr : p ∣ r+1 := (Finset.mem_filter.mp hr).2 ▸ div r
      have hs : p ∈ S := hXS (Finset.mem_filter.mp ((Finset.mem_union.mp hm).resolve_left
        (fun h => hz (by simpa only [Finset.mem_insert,Finset.mem_singleton] using h)))).1
      exact uniq p hpr (hp p hs).2 (hout p hs)
        q (hRS (rootR (hM (Finset.mem_filter.mp hq).1)))
        r (hRS (rootR (hM (Finset.mem_filter.mp hr).1))) hdq hdr
  have mixed := Core19181Reflection.charge_bound M (donors X) label cap (fun p => mass (floorFor p))
    lab count (fun p hm => by
      have h : (1:ℚ) < floorFor p := by exact_mod_cast (donor_data p (universe hm)).2.1
      exact div_nonneg (by norm_num) (by linarith)) (fun q hq => by
      have hr := rootR (hM hq)
      have h := min_donor (hmin hr) (hmod hr) (hp q (hRS hr)).1 (universe (lab q hq)) (div q)
      have hp : (1:ℚ) < floorFor (label q) := by exact_mod_cast (donor_data _ (universe (lab q hq))).2.1
      have hcast : (floorFor (label q):ℚ) ≤ q := by exact_mod_cast h
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  have pure := pure_sum T (fun q h => hmin (rootR (hT h))) (fun q h => (hp q (hRS (rootR (hT h)))).1) (by
    intro q h
    have he : oddPart q=1 := not_not.mp (Finset.mem_filter.mp h).2
    refine ⟨(q+1).factorization 2, ?_⟩
    have hm : 2^(q+1).factorization 2 * oddPart q=q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    simpa only [he,mul_one] using hm.symm)
  have mass_le : (∑ q ∈ roots R, mass q) ≤ totalCost X := by
    have split : (∑ q ∈ M, mass q) + (∑ q ∈ T, mass q) = ∑ q ∈ roots R, mass q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    dsimp only [totalCost]
    linarith only [split,mixed,pure]
  have hfpos (q : ℕ) : 0 ≤ abundance q := by dsimp [abundance]; positivity
  have hf1 (q : ℕ) : 1 ≤ abundance q := by
    have h : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    dsimp [abundance]; linarith
  have hbF : base ∪ X ⊆ F := Finset.subset_union_left
  have hrest : F \ (base ∪ X) ⊆ I := by
    intro p h
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_union.mp hm).resolve_left hn
  have hfweight : (∏ q ∈ F, abundance q) ≤ (102/101) * ∏ q ∈ base ∪ X, abundance q := by
    rw [← Finset.prod_sdiff hbF]
    exact mul_le_mul_of_nonneg_right ((Finset.prod_le_prod_of_subset_of_one_le hrest
      (fun q _ => hfpos q) (fun q _ _ => hf1 q)).trans hIf) (Finset.prod_nonneg (fun q _ => hfpos q))
  have hidx := full_index hp E
  rw [← Finset.prod_sdiff hF] at hidx
  have hprod0 : 0 ≤ ∏ q ∈ R, abundance q := Finset.prod_nonneg fun q _ => hfpos q
  have hweight : (2:ℚ) ≤ W X * ∏ q ∈ R, (1+1/(q:ℚ)) := by
    have hscaled := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfweight hprod0)
      (by positivity : (0:ℚ) ≤ (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core))
    change 2 ≤ (1+1/(2:ℚ)^15)*((coreSum:ℚ)/core)*((∏ q ∈ R, abundance q)*(∏ q ∈ F, abundance q)) at hidx
    change 2 ≤ _ * ∏ q ∈ R, abundance q
    exact (hidx.trans hscaled).trans_eq (by dsimp only [W]; ring)
  obtain ⟨hW,hMlt,hchk⟩ := masks X (Finset.mem_powerset.mpr hXs)
  exact Core19181Reflection.reject_node (fun q h => hp q (hRS h))
    (Core19181.node_unique (F:=F) hp hout E) hW hweight mass_le hMlt hchk

end OtherResidues
end Core19181

namespace Core19181Packed

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem fixedCoreChunk :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let buckets : Array ℕ := #[
    491363, 37261057798822863275694019, 1363265304310482825456210144265991, 62930973971, 20621265648227, 224928265821771583, 28926832215763, 16657602944537892293054412841,
    9635935302027976004461, 12615534671928861381833599, 125785846364016312113, 36726526382879941813, 46697412258487897, 70717034942662206847259533409, 2314562150594069, 172961575311379291193,
    131213437927414100171, 1595054599072508771, 1712050664174016541249659401, 117638682820516427, 1215699069012717539493432002238449, 136439129281183672892477, 1440113831164199773, 15094948554162608847304164217070969,
    518210882724948265111219, 6453797729543641181, 63351411159597587149644919326842869, 177975991553251482551, 331046122511413, 1663749706984431525882373, 9770366022251, 449826465501924566937941,
    2581246162049, 2826465623296721392201, 2415867418880135852772263, 5553467872286511365692151, 21237042575294773860251106662663, 2172284284324635521, 23817962188633812542076203399, 53647348764073,
    1545380138393045179493189321155956829, 14217342613349, 981454135867808917427, 512992641279570859983553768711, 4975177438499, 17559187496052103335419023959171338699, 112189391792216103082557369239, 19447807088164283776499,
    2173308089764169741, 261519063118712976731837793687312585503, 15299171216185184976551205928455017, 7679527647721911167, 250239238694629838748751497171090208319669633, 250380302274122823136729, 247126861193906383903364376594709, 493666360752450549724453,
    5613661899545998693, 378969765264347, 1031022430786653160355099202321715922579, 6994854831967010320361081, 59688211919251562850186777775195289, 348197589837285041406788099601863564022386111099, 34147541157351551071314082692329, 799583220722519,
    12869820444571594554316554460436347, 111557118733, 1592424922495664470077712494607, 6003897083461, 20166858589, 25582665376631628352386059, 5219014069449542671073, 17587685103977293807,
    17969106098545843, 2866549723, 17416303088118309960831341, 32221163415911, 690709694239770142397, 49621570524201369085147783211, 456921139698232383977729639, 436565462937211,
    222700672185451255680907866447161, 29569022670877339968344005452577289, 14887442587619567894244313, 240253534583960281, 9030999478860880892263577830388179691, 72278607210615202236214339493293, 29319193055033908781356813025178229, 199883,
    392500625729556397, 101170362870629787409, 1184138634185129865413529320320333, 69476774456900811474950133677923, 9099461711856997625894011848737, 153091449569197, 82775816179530986639524646269810644723248723507607342116202001283590181, 326900174205855388830487,
    95021316149, 60179708779, 1227182691493841, 25685594217361291, 51891231470535282082484470540885702654038721, 2486384990945813, 5183414060378311496481481, 980813481367367707,
    75107440841596864821431, 16963064848334897508151686229, 15103688151956969113437628391, 59102305179494168725909265407033, 80798724734385424151392209884923, 133031557860050676388043171290949, 119414700771089, 125849880278918910019255793,
    142236744255832712882434747, 4964443740016981400632497165540061661, 6954260662694677425406554471709, 17987608496098667749249, 5695157932094809001, 4615658131290867991153, 17585144338327347092889811056496470855125993, 141926084333506901,
    9846290313026711408824405937244553197116765793843542333577401, 432047848432229420830761204159046774526839, 8725121213337351813587674988334161635461583, 25863543954004870200706857955303012151441, 19590446912215723698658149801383958239579183619723414594113, 35066923747641305011382975011, 7577710380271477893564095464635318661563410686816771974135562675209115855907091489482857028595316262483913989384685507955506439855905111032029060746398517104895350965931208328667681533348025441318974360471334602960754934727848237424523628159937461357505753678924924821021548851577606684826950022122748559388091195573060917980511655134279174601413946040010949766177887722762737672560752300572246716022579633
  ]
  let hint (q : ℕ) : ℕ :=
    if q = 9271 then 73 else
    if q = 13207 then 47 else
    if q = 13393 then 59 else
    if q = 495553 then 277 else
    if q = 2885960191 then 89 else
    q.gcd (buckets[q % 127]?.getD 1)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step :=
    if 2*den s ≤ 2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool :=
    Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  accepted 41 (6,[19,19,181],19) = true := by
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let buckets : Array ℕ := #[
    491363, 37261057798822863275694019, 1363265304310482825456210144265991, 62930973971, 20621265648227, 224928265821771583, 28926832215763, 16657602944537892293054412841,
    9635935302027976004461, 12615534671928861381833599, 125785846364016312113, 36726526382879941813, 46697412258487897, 70717034942662206847259533409, 2314562150594069, 172961575311379291193,
    131213437927414100171, 1595054599072508771, 1712050664174016541249659401, 117638682820516427, 1215699069012717539493432002238449, 136439129281183672892477, 1440113831164199773, 15094948554162608847304164217070969,
    518210882724948265111219, 6453797729543641181, 63351411159597587149644919326842869, 177975991553251482551, 331046122511413, 1663749706984431525882373, 9770366022251, 449826465501924566937941,
    2581246162049, 2826465623296721392201, 2415867418880135852772263, 5553467872286511365692151, 21237042575294773860251106662663, 2172284284324635521, 23817962188633812542076203399, 53647348764073,
    1545380138393045179493189321155956829, 14217342613349, 981454135867808917427, 512992641279570859983553768711, 4975177438499, 17559187496052103335419023959171338699, 112189391792216103082557369239, 19447807088164283776499,
    2173308089764169741, 261519063118712976731837793687312585503, 15299171216185184976551205928455017, 7679527647721911167, 250239238694629838748751497171090208319669633, 250380302274122823136729, 247126861193906383903364376594709, 493666360752450549724453,
    5613661899545998693, 378969765264347, 1031022430786653160355099202321715922579, 6994854831967010320361081, 59688211919251562850186777775195289, 348197589837285041406788099601863564022386111099, 34147541157351551071314082692329, 799583220722519,
    12869820444571594554316554460436347, 111557118733, 1592424922495664470077712494607, 6003897083461, 20166858589, 25582665376631628352386059, 5219014069449542671073, 17587685103977293807,
    17969106098545843, 2866549723, 17416303088118309960831341, 32221163415911, 690709694239770142397, 49621570524201369085147783211, 456921139698232383977729639, 436565462937211,
    222700672185451255680907866447161, 29569022670877339968344005452577289, 14887442587619567894244313, 240253534583960281, 9030999478860880892263577830388179691, 72278607210615202236214339493293, 29319193055033908781356813025178229, 199883,
    392500625729556397, 101170362870629787409, 1184138634185129865413529320320333, 69476774456900811474950133677923, 9099461711856997625894011848737, 153091449569197, 82775816179530986639524646269810644723248723507607342116202001283590181, 326900174205855388830487,
    95021316149, 60179708779, 1227182691493841, 25685594217361291, 51891231470535282082484470540885702654038721, 2486384990945813, 5183414060378311496481481, 980813481367367707,
    75107440841596864821431, 16963064848334897508151686229, 15103688151956969113437628391, 59102305179494168725909265407033, 80798724734385424151392209884923, 133031557860050676388043171290949, 119414700771089, 125849880278918910019255793,
    142236744255832712882434747, 4964443740016981400632497165540061661, 6954260662694677425406554471709, 17987608496098667749249, 5695157932094809001, 4615658131290867991153, 17585144338327347092889811056496470855125993, 141926084333506901,
    9846290313026711408824405937244553197116765793843542333577401, 432047848432229420830761204159046774526839, 8725121213337351813587674988334161635461583, 25863543954004870200706857955303012151441, 19590446912215723698658149801383958239579183619723414594113, 35066923747641305011382975011, 7577710380271477893564095464635318661563410686816771974135562675209115855907091489482857028595316262483913989384685507955506439855905111032029060746398517104895350965931208328667681533348025441318974360471334602960754934727848237424523628159937461357505753678924924821021548851577606684826950022122748559388091195573060917980511655134279174601413946040010949766177887722762737672560752300572246716022579633
  ]
  let hint (q : ℕ) : ℕ :=
    if q = 9271 then 73 else
    if q = 13207 then 47 else
    if q = 13393 then 59 else
    if q = 495553 then 277 else
    if q = 2885960191 then 89 else
    q.gcd (buckets[q % 127]?.getD 1)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step :=
    if 2*den s ≤ 2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool :=
    Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  change accepted 41 (6,[19,19,181],19) = true
  have joined {s v w : St} {k : ℕ} (h : Hit)
      (hl : accepted k v = true) (hr : accepted k w = true)
      (he : step s = .inr (.inr (h,v,w))) : accepted (k+1) s = true := by
    change (match step s with
      | .inl _ => true
      | .inr (.inl v') => accepted k v'
      | .inr (.inr (_,v',w')) => accepted k v' && accepted k w') = true
    simp [he,hl,hr]
  have c0 : accepted 40 (8,[19,19,181],19) = true := by decide +kernel

  have c1 : accepted 38 (32,[19,19,181,7],22) = true := by decide +kernel

  have c2 : accepted 37 (38,[19,19,181,7,31],27) = true := by decide +kernel

  have c3 : accepted 35 (74,[19,181,7,31,37],28) = true := by decide +kernel

  have c4 : accepted 34 (128,[19,181,7,31,73],29) = true := by decide +kernel

  have c5 : accepted 32 (224,[19,181,7,31,73,127],36) = true := by decide +kernel

  have c6 : accepted 30 (992,[19,181,31,73,127,223],41) = true := by decide +kernel

  have c7 : accepted 29 (1448,[19,181,73,127,223,991],46) = true := by decide +kernel

  have c8 : accepted 28 (1784,[19,73,127,223,991,1447],49) = true := by decide +kernel

  have c9 : accepted 27 (37658,[19,73,127,991,1447,1783],52) = true := by decide +kernel

  have c10 : accepted 27 (37658,[73,127,1447,1783,37657],53) = true := by decide +kernel

  have c11 : accepted 28 (1784,[19,73,127,991,1447,1783],52) = true :=
    joined (37657,18829,1) c9 c10 (by decide +kernel)

  have c12 : accepted 29 (1448,[19,73,127,223,991,1447],49) = true :=
    joined (1783,223,3) c8 c11 (by decide +kernel)

  have c13 : accepted 30 (992,[19,181,73,127,223,991],46) = true :=
    joined (1447,181,3) c7 c12 (by decide +kernel)

  have c14 : accepted 31 (608,[19,181,31,73,127,223],41) = true :=
    joined (991,31,5) c6 c13 (by decide +kernel)

  have c15 : accepted 29 (3968,[181,31,73,127,223,607],46) = true := by decide +kernel

  have c16 : accepted 28 (5792,[181,73,127,223,607,3967],53) = true := by decide +kernel

  have c17 : accepted 27 (7934,[73,127,223,607,3967,5791],58) = true := by decide +kernel

  have c18 : accepted 25 (19424,[73,127,223,607,5791,7933],59) = true := by decide +kernel

  have c19 : accepted 24 (46328,[73,127,223,5791,7933,19423],64) = true := by decide +kernel

  have c20 : accepted 24 (46328,[73,127,223,7933,19423,46327],67) = true := by decide +kernel

  have c21 : accepted 25 (19424,[73,127,223,5791,7933,19423],64) = true :=
    joined (46327,5791,3) c19 c20 (by decide +kernel)

  have c22 : accepted 26 (18542,[73,127,223,607,5791,7933],59) = true :=
    joined (19423,607,5) c18 c21 (by decide +kernel)

  have c23 : accepted 26 (18542,[223,607,5791,7933,18541],60) = true := by decide +kernel

  have c24 : accepted 27 (7934,[73,127,223,607,5791,7933],59) = true :=
    joined (18541,9271,1) c22 c23 (by decide +kernel)

  have c25 : accepted 28 (5792,[73,127,223,607,3967,5791],58) = true :=
    joined (7933,3967,1) c17 c24 (by decide +kernel)

  have c26 : accepted 29 (3968,[181,73,127,223,607,3967],53) = true :=
    joined (5791,181,5) c16 c25 (by decide +kernel)

  have c27 : accepted 30 (1784,[181,31,73,127,223,607],46) = true :=
    joined (3967,31,7) c15 c26 (by decide +kernel)

  have c28 : accepted 27 (23168,[181,31,73,127,607,1783],49) = true := by decide +kernel

  have c29 : accepted 26 (37634,[31,73,127,607,1783,23167],56) = true := by decide +kernel

  have c30 : accepted 24 (131072,[73,127,1783,23167,37633],57) = true := by decide +kernel

  have c31 : accepted 22 (228224,[73,127,1783,23167,37633,131071],74) = true := by decide +kernel

  have c32 : accepted 22 (228224,[73,127,23167,37633,131071,228223],81) = true := by decide +kernel

  have c33 : accepted 23 (149504,[73,127,1783,23167,37633,131071],74) = true :=
    joined (228223,1783,7) c31 c32 (by decide +kernel)

  have c34 : accepted 23 (149504,[127,1783,23167,37633,131071,149503],85) = true := by decide +kernel

  have c35 : accepted 24 (131072,[73,127,1783,23167,37633,131071],74) = true :=
    joined (149503,73,11) c33 c34 (by decide +kernel)

  have c36 : accepted 25 (74168,[73,127,1783,23167,37633],57) = true :=
    joined (131071,1,17) c30 c35 (by decide +kernel)

  have c37 : accepted 25 (74168,[1783,23167,37633,74167],60) = true := by decide +kernel

  have c38 : accepted 26 (37634,[73,127,1783,23167,37633],57) = true :=
    joined (74167,9271,3) c36 c37 (by decide +kernel)

  have c39 : accepted 27 (23168,[31,73,127,607,1783,23167],56) = true :=
    joined (37633,18817,1) c29 c38 (by decide +kernel)

  have c40 : accepted 28 (19424,[181,31,73,127,607,1783],49) = true :=
    joined (23167,181,7) c28 c39 (by decide +kernel)

  have c41 : accepted 23 (131072,[181,31,73,127,1783,19423],54) = true := by decide +kernel

  have c42 : accepted 22 (149504,[181,31,73,127,1783,19423,131071],71) = true := by decide +kernel

  have c43 : accepted 21 (155384,[181,31,127,1783,19423,131071,149503],82) = true := by decide +kernel

  have c44 : accepted 20 (228224,[181,31,127,1783,131071,149503,155383],85) = true := by decide +kernel

  have c45 : accepted 19 (253952,[181,31,127,131071,149503,155383,228223],92) = true := by decide +kernel

  have c46 : accepted 18 (370688,[181,127,131071,149503,155383,228223,253951],105) = true := by decide +kernel

  have c47 : accepted 16 (524288,[127,131071,149503,155383,228223,253951,370687],116) = true := by decide +kernel

  have c48 : accepted 14 (8126432,[127,131071,149503,155383,228223,253951,370687,524287],135) = true := by decide +kernel

  have c49 : accepted 13 (16252862,[127,131071,149503,155383,228223,370687,524287,8126431],140) = true := by decide +kernel

  have c50 : accepted 13 (16252862,[127,131071,149503,155383,228223,370687,524287,16252861],141) = true := by decide +kernel

  have c51 : accepted 14 (8126432,[127,131071,149503,155383,228223,370687,524287,8126431],140) = true :=
    joined (16252861,8126431,1) c49 c50 (by decide +kernel)

  have c52 : accepted 15 (4194272,[127,131071,149503,155383,228223,253951,370687,524287],135) = true :=
    joined (8126431,253951,5) c48 c51 (by decide +kernel)

  have c53 : accepted 15 (4194272,[127,149503,155383,228223,253951,370687,524287,4194271],140) = true := by decide +kernel

  have c54 : accepted 16 (524288,[127,131071,149503,155383,228223,253951,370687,524287],135) = true :=
    joined (4194271,131071,5) c52 c53 (by decide +kernel)

  have c55 : accepted 17 (507902,[127,131071,149503,155383,228223,253951,370687],116) = true :=
    joined (524287,1,19) c47 c54 (by decide +kernel)

  have c56 : accepted 17 (507902,[127,131071,149503,155383,228223,370687,507901],117) = true := by decide +kernel

  have c57 : accepted 18 (370688,[127,131071,149503,155383,228223,253951,370687],116) = true :=
    joined (507901,253951,1) c55 c56 (by decide +kernel)

  have c58 : accepted 19 (253952,[181,127,131071,149503,155383,228223,253951],105) = true :=
    joined (370687,181,11) c46 c57 (by decide +kernel)

  have c59 : accepted 20 (228224,[181,31,127,131071,149503,155383,228223],92) = true :=
    joined (253951,31,13) c45 c58 (by decide +kernel)

  have c60 : accepted 21 (155384,[181,31,127,1783,131071,149503,155383],85) = true :=
    joined (228223,1783,7) c44 c59 (by decide +kernel)

  have c61 : accepted 22 (149504,[181,31,127,1783,19423,131071,149503],82) = true :=
    joined (155383,19423,3) c43 c60 (by decide +kernel)

  have c62 : accepted 23 (131072,[181,31,73,127,1783,19423,131071],71) = true :=
    joined (149503,73,11) c42 c61 (by decide +kernel)

  have c63 : accepted 24 (92672,[181,31,73,127,1783,19423],54) = true :=
    joined (131071,1,17) c41 c62 (by decide +kernel)

  have c64 : accepted 23 (131072,[31,73,127,1783,19423,92671],63) = true := by decide +kernel

  have c65 : accepted 21 (155384,[31,73,127,1783,19423,92671,131071],80) = true := by decide +kernel

  have c66 : accepted 19 (253952,[31,73,127,1783,92671,131071,155383],83) = true := by decide +kernel

  have c67 : accepted 19 (253952,[73,127,1783,92671,131071,155383,253951],96) = true := by decide +kernel

  have c68 : accepted 20 (228224,[31,73,127,1783,92671,131071,155383],83) = true :=
    joined (253951,31,13) c66 c67 (by decide +kernel)

  have c69 : accepted 19 (253952,[31,73,127,92671,131071,155383,228223],90) = true := by decide +kernel

  have c70 : accepted 19 (253952,[73,127,92671,131071,155383,228223,253951],103) = true := by decide +kernel

  have c71 : accepted 20 (228224,[31,73,127,92671,131071,155383,228223],90) = true :=
    joined (253951,31,13) c69 c70 (by decide +kernel)

  have c72 : accepted 21 (155384,[31,73,127,1783,92671,131071,155383],83) = true :=
    joined (228223,1783,7) c68 c71 (by decide +kernel)

  have c73 : accepted 22 (149504,[31,73,127,1783,19423,92671,131071],80) = true :=
    joined (155383,19423,3) c65 c72 (by decide +kernel)

  have c74 : accepted 20 (228224,[31,127,1783,19423,92671,131071,149503],91) = true := by decide +kernel

  have c75 : accepted 19 (253952,[31,127,19423,92671,131071,149503,228223],98) = true := by decide +kernel

  have c76 : accepted 18 (2965472,[127,19423,92671,131071,149503,228223,253951],111) = true := by decide +kernel

  have c77 : accepted 18 (2965472,[127,19423,131071,149503,228223,253951,2965471],116) = true := by decide +kernel

  have c78 : accepted 19 (253952,[127,19423,92671,131071,149503,228223,253951],111) = true :=
    joined (2965471,92671,5) c76 c77 (by decide +kernel)

  have c79 : accepted 20 (228224,[31,127,19423,92671,131071,149503,228223],98) = true :=
    joined (253951,31,13) c75 c78 (by decide +kernel)

  have c80 : accepted 21 (155384,[31,127,1783,19423,92671,131071,149503],91) = true :=
    joined (228223,1783,7) c74 c79 (by decide +kernel)

  have c81 : accepted 20 (524288,[31,127,1783,92671,131071,149503,155383],94) = true := by decide +kernel

  have c82 : accepted 19 (2965472,[31,127,1783,92671,131071,149503,155383,524287],113) = true := by decide +kernel

  have c83 : accepted 19 (2965472,[31,127,1783,131071,149503,155383,524287,2965471],118) = true := by decide +kernel

  have c84 : accepted 20 (524288,[31,127,1783,92671,131071,149503,155383,524287],113) = true :=
    joined (2965471,92671,5) c82 c83 (by decide +kernel)

  have c85 : accepted 21 (155384,[31,127,1783,92671,131071,149503,155383],94) = true :=
    joined (524287,1,19) c81 c84 (by decide +kernel)

  have c86 : accepted 22 (149504,[31,127,1783,19423,92671,131071,149503],91) = true :=
    joined (155383,19423,3) c80 c85 (by decide +kernel)

  have c87 : accepted 23 (131072,[31,73,127,1783,19423,92671,131071],80) = true :=
    joined (149503,73,11) c73 c86 (by decide +kernel)

  have c88 : accepted 24 (92672,[31,73,127,1783,19423,92671],63) = true :=
    joined (131071,1,17) c64 c87 (by decide +kernel)

  have c89 : accepted 25 (74168,[181,31,73,127,1783,19423],54) = true :=
    joined (92671,181,9) c63 c88 (by decide +kernel)

  have c90 : accepted 23 (131072,[181,31,1783,19423,74167],57) = true := by decide +kernel

  have c91 : accepted 22 (155384,[181,31,1783,19423,74167,131071],74) = true := by decide +kernel

  have c92 : accepted 21 (228224,[181,31,1783,74167,131071,155383],77) = true := by decide +kernel

  have c93 : accepted 20 (524288,[181,31,74167,131071,155383,228223],84) = true := by decide +kernel

  have c94 : accepted 19 (16777184,[181,31,74167,131071,155383,228223,524287],103) = true := by decide +kernel

  have c95 : accepted 19 (16777184,[181,31,74167,131071,155383,228223,16777183],108) = true := by decide +kernel

  have c96 : accepted 20 (524288,[181,31,74167,131071,155383,228223,524287],103) = true :=
    joined (16777183,524287,5) c94 c95 (by decide +kernel)

  have c97 : accepted 21 (228224,[181,31,74167,131071,155383,228223],84) = true :=
    joined (524287,1,19) c93 c96 (by decide +kernel)

  have c98 : accepted 22 (155384,[181,31,1783,74167,131071,155383],77) = true :=
    joined (228223,1783,7) c92 c97 (by decide +kernel)

  have c99 : accepted 23 (131072,[181,31,1783,19423,74167,131071],74) = true :=
    joined (155383,19423,3) c91 c98 (by decide +kernel)

  have c100 : accepted 24 (92672,[181,31,1783,19423,74167],57) = true :=
    joined (131071,1,17) c90 c99 (by decide +kernel)

  have c101 : accepted 24 (92672,[31,1783,19423,74167,92671],66) = true := by decide +kernel

  have c102 : accepted 25 (74168,[181,31,1783,19423,74167],57) = true :=
    joined (92671,181,9) c100 c101 (by decide +kernel)

  have c103 : accepted 26 (63488,[181,31,73,127,1783,19423],54) = true :=
    joined (74167,9271,3) c89 c102 (by decide +kernel)

  have c104 : accepted 23 (131072,[181,73,127,1783,19423,63487],65) = true := by decide +kernel

  have c105 : accepted 21 (155384,[181,73,127,1783,19423,63487,131071],82) = true := by decide +kernel

  have c106 : accepted 21 (155384,[181,73,127,1783,63487,131071,155383],85) = true := by decide +kernel

  have c107 : accepted 22 (149504,[181,73,127,1783,19423,63487,131071],82) = true :=
    joined (155383,19423,3) c105 c106 (by decide +kernel)

  have c108 : accepted 22 (149504,[181,127,1783,19423,63487,131071,149503],93) = true := by decide +kernel

  have c109 : accepted 23 (131072,[181,73,127,1783,19423,63487,131071],82) = true :=
    joined (149503,73,11) c107 c108 (by decide +kernel)

  have c110 : accepted 24 (92672,[181,73,127,1783,19423,63487],65) = true :=
    joined (131071,1,17) c104 c109 (by decide +kernel)

  have c111 : accepted 24 (92672,[73,127,1783,19423,63487,92671],74) = true := by decide +kernel

  have c112 : accepted 25 (74168,[181,73,127,1783,19423,63487],65) = true :=
    joined (92671,181,9) c110 c111 (by decide +kernel)

  have c113 : accepted 25 (74168,[181,1783,19423,63487,74167],68) = true := by decide +kernel

  have c114 : accepted 26 (63488,[181,73,127,1783,19423,63487],65) = true :=
    joined (74167,9271,3) c112 c113 (by decide +kernel)

  have c115 : accepted 27 (44888,[181,31,73,127,1783,19423],54) = true :=
    joined (63487,31,11) c103 c114 (by decide +kernel)

  have c116 : accepted 27 (44888,[73,127,1783,19423,44887],57) = true := by decide +kernel

  have c117 : accepted 28 (19424,[181,31,73,127,1783,19423],54) = true :=
    joined (44887,5611,3) c115 c116 (by decide +kernel)

  have c118 : accepted 29 (18542,[181,31,73,127,607,1783],49) = true :=
    joined (19423,607,5) c40 c117 (by decide +kernel)

  have c119 : accepted 25 (92672,[181,31,607,1783,18541],50) = true := by decide +kernel

  have c120 : accepted 24 (131072,[31,607,1783,18541,92671],59) = true := by decide +kernel

  have c121 : accepted 23 (228224,[31,607,1783,18541,92671,131071],76) = true := by decide +kernel

  have c122 : accepted 23 (228224,[31,607,18541,92671,131071,228223],83) = true := by decide +kernel

  have c123 : accepted 24 (131072,[31,607,1783,18541,92671,131071],76) = true :=
    joined (228223,1783,7) c121 c122 (by decide +kernel)

  have c124 : accepted 25 (92672,[31,607,1783,18541,92671],59) = true :=
    joined (131071,1,17) c120 c123 (by decide +kernel)

  have c125 : accepted 26 (63488,[181,31,607,1783,18541],50) = true :=
    joined (92671,181,9) c119 c124 (by decide +kernel)

  have c126 : accepted 26 (63488,[181,607,1783,18541,63487],61) = true := by decide +kernel

  have c127 : accepted 27 (44888,[181,31,607,1783,18541],50) = true :=
    joined (63487,31,11) c125 c126 (by decide +kernel)

  have c128 : accepted 27 (44888,[607,1783,18541,44887],53) = true := by decide +kernel

  have c129 : accepted 28 (37634,[181,31,607,1783,18541],50) = true :=
    joined (44887,5611,3) c127 c128 (by decide +kernel)

  have c130 : accepted 28 (37634,[181,1783,18541,37633],51) = true := by decide +kernel

  have c131 : accepted 29 (18542,[181,31,607,1783,18541],50) = true :=
    joined (37633,18817,1) c129 c130 (by decide +kernel)

  have c132 : accepted 30 (1784,[181,31,73,127,607,1783],49) = true :=
    joined (18541,9271,1) c118 c131 (by decide +kernel)

  have c133 : accepted 31 (608,[181,31,73,127,223,607],46) = true :=
    joined (1783,223,3) c27 c132 (by decide +kernel)

  have c134 : accepted 32 (224,[19,181,31,73,127,223],41) = true :=
    joined (607,19,5) c14 c133 (by decide +kernel)

  have c135 : accepted 33 (152,[19,181,7,31,73,127],36) = true :=
    joined (223,7,5) c5 c134 (by decide +kernel)

  have c136 : accepted 31 (9344,[181,7,31,73,127,151],39) = true := by decide +kernel

  have c137 : accepted 29 (28448,[181,7,31,127,151,9343],46) = true := by decide +kernel

  have c138 : accepted 26 (63488,[181,31,151,9343,28447],51) = true := by decide +kernel

  have c139 : accepted 26 (63488,[181,151,9343,28447,63487],62) = true := by decide +kernel

  have c140 : accepted 27 (56894,[181,31,151,9343,28447],51) = true :=
    joined (63487,31,11) c138 c139 (by decide +kernel)

  have c141 : accepted 26 (253952,[181,31,151,9343,56893],52) = true := by decide +kernel

  have c142 : accepted 26 (253952,[181,151,9343,56893,253951],65) = true := by decide +kernel

  have c143 : accepted 27 (56894,[181,31,151,9343,56893],52) = true :=
    joined (253951,31,13) c141 c142 (by decide +kernel)

  have c144 : accepted 28 (44888,[181,31,151,9343,28447],51) = true :=
    joined (56893,28447,1) c140 c143 (by decide +kernel)

  have c145 : accepted 28 (44888,[151,9343,28447,44887],54) = true := by decide +kernel

  have c146 : accepted 29 (28448,[181,31,151,9343,28447],51) = true :=
    joined (44887,5611,3) c144 c145 (by decide +kernel)

  have c147 : accepted 30 (23168,[181,7,31,127,151,9343],46) = true :=
    joined (28447,889,5) c137 c146 (by decide +kernel)

  have c148 : accepted 28 (131072,[7,31,127,151,9343,23167],53) = true := by decide +kernel

  have c149 : accepted 25 (253952,[7,31,127,151,9343,23167,131071],70) = true := by decide +kernel

  have c150 : accepted 21 (524288,[7,127,151,9343,23167,131071,253951],83) = true := by decide +kernel

  have c151 : accepted 19 (917504,[7,127,151,9343,23167,131071,253951,524287],102) = true := by decide +kernel

  have c152 : accepted 19 (917504,[127,151,9343,23167,131071,253951,524287,917503],119) = true := by decide +kernel

  have c153 : accepted 20 (741344,[7,127,151,9343,23167,131071,253951,524287],102) = true :=
    joined (917503,7,17) c151 c152 (by decide +kernel)

  have c154 : accepted 19 (1820672,[7,127,151,9343,131071,253951,524287,741343],107) = true := by decide +kernel

  have c155 : accepted 18 (8126432,[151,9343,131071,253951,524287,741343,1820671],118) = true := by decide +kernel

  have c156 : accepted 15 (16252862,[151,9343,131071,524287,741343,1820671,8126431],123) = true := by decide +kernel

  have c157 : accepted 15 (16252862,[151,9343,131071,524287,741343,1820671,16252861],124) = true := by decide +kernel

  have c158 : accepted 16 (14565368,[151,9343,131071,524287,741343,1820671,8126431],123) = true :=
    joined (16252861,8126431,1) c156 c157 (by decide +kernel)

  have c159 : accepted 16 (14565368,[151,9343,131071,524287,741343,8126431,14565367],126) = true := by decide +kernel

  have c160 : accepted 17 (11286344,[151,9343,131071,524287,741343,1820671,8126431],123) = true :=
    joined (14565367,1820671,3) c158 c159 (by decide +kernel)

  have c161 : accepted 17 (11286344,[131071,524287,741343,1820671,8126431,11286343],126) = true := by decide +kernel

  have c162 : accepted 18 (8126432,[151,9343,131071,524287,741343,1820671,8126431],123) = true :=
    joined (11286343,1410793,3) c160 c161 (by decide +kernel)

  have c163 : accepted 19 (1820672,[151,9343,131071,253951,524287,741343,1820671],118) = true :=
    joined (8126431,253951,5) c155 c162 (by decide +kernel)

  have c164 : accepted 20 (741344,[7,127,151,9343,131071,253951,524287,741343],107) = true :=
    joined (1820671,889,11) c154 c163 (by decide +kernel)

  have c165 : accepted 21 (524288,[7,127,151,9343,23167,131071,253951,524287],102) = true :=
    joined (741343,23167,5) c153 c164 (by decide +kernel)

  have c166 : accepted 22 (523208,[7,127,151,9343,23167,131071,253951],83) = true :=
    joined (524287,1,19) c150 c165 (by decide +kernel)

  have c167 : accepted 22 (523208,[127,151,23167,131071,253951,523207],86) = true := by decide +kernel

  have c168 : accepted 23 (507902,[7,127,151,9343,23167,131071,253951],83) = true :=
    joined (523207,65401,3) c166 c167 (by decide +kernel)

  have c169 : accepted 21 (524288,[7,127,151,9343,23167,131071,507901],84) = true := by decide +kernel

  have c170 : accepted 18 (11286344,[7,127,151,9343,23167,131071,507901,524287],103) = true := by decide +kernel

  have c171 : accepted 18 (11286344,[7,127,23167,131071,507901,524287,11286343],106) = true := by decide +kernel

  have c172 : accepted 19 (8658944,[7,127,151,9343,23167,131071,507901,524287],103) = true :=
    joined (11286343,1410793,3) c170 c171 (by decide +kernel)

  have c173 : accepted 19 (8658944,[127,9343,23167,131071,507901,524287,8658943],116) = true := by decide +kernel

  have c174 : accepted 20 (6996434,[7,127,151,9343,23167,131071,507901,524287],103) = true :=
    joined (8658943,1057,13) c172 c173 (by decide +kernel)

  have c175 : accepted 20 (6996434,[7,127,9343,131071,507901,524287,6996433],104) = true := by decide +kernel

  have c176 : accepted 21 (524288,[7,127,151,9343,23167,131071,507901,524287],103) = true :=
    joined (6996433,3498217,1) c174 c175 (by decide +kernel)

  have c177 : accepted 22 (523208,[7,127,151,9343,23167,131071,507901],84) = true :=
    joined (524287,1,19) c169 c176 (by decide +kernel)

  have c178 : accepted 22 (523208,[127,151,23167,131071,507901,523207],87) = true := by decide +kernel

  have c179 : accepted 23 (507902,[7,127,151,9343,23167,131071,507901],84) = true :=
    joined (523207,65401,3) c177 c178 (by decide +kernel)

  have c180 : accepted 24 (455168,[7,127,151,9343,23167,131071,253951],83) = true :=
    joined (507901,253951,1) c168 c179 (by decide +kernel)

  have c181 : accepted 23 (741344,[151,9343,23167,131071,253951,455167],92) = true := by decide +kernel

  have c182 : accepted 23 (741344,[151,9343,131071,253951,455167,741343],97) = true := by decide +kernel

  have c183 : accepted 24 (455168,[151,9343,23167,131071,253951,455167],92) = true :=
    joined (741343,23167,5) c181 c182 (by decide +kernel)

  have c184 : accepted 25 (253952,[7,127,151,9343,23167,131071,253951],83) = true :=
    joined (455167,889,9) c180 c183 (by decide +kernel)

  have c185 : accepted 26 (220472,[7,31,127,151,9343,23167,131071],70) = true :=
    joined (253951,31,13) c149 c184 (by decide +kernel)

  have c186 : accepted 26 (220472,[151,9343,23167,131071,220471],73) = true := by decide +kernel

  have c187 : accepted 27 (149792,[7,31,127,151,9343,23167,131071],70) = true :=
    joined (220471,27559,3) c185 c186 (by decide +kernel)

  have c188 : accepted 27 (149792,[7,127,9343,23167,131071,149791],75) = true := by decide +kernel

  have c189 : accepted 28 (131072,[7,31,127,151,9343,23167,131071],70) = true :=
    joined (149791,4681,5) c187 c188 (by decide +kernel)

  have c190 : accepted 29 (111104,[7,31,127,151,9343,23167],53) = true :=
    joined (131071,1,17) c148 c189 (by decide +kernel)

  have c191 : accepted 29 (111104,[127,151,9343,23167,111103],62) = true := by decide +kernel

  have c192 : accepted 30 (23168,[7,31,127,151,9343,23167],53) = true :=
    joined (111103,217,9) c190 c191 (by decide +kernel)

  have c193 : accepted 31 (9344,[181,7,31,127,151,9343],46) = true :=
    joined (23167,181,7) c147 c192 (by decide +kernel)

  have c194 : accepted 32 (7874,[181,7,31,73,127,151],39) = true :=
    joined (9343,73,7) c136 c193 (by decide +kernel)

  have c195 : accepted 30 (62984,[181,7,73,151,7873],40) = true := by decide +kernel

  have c196 : accepted 28 (92672,[181,7,73,151,62983],43) = true := by decide +kernel

  have c197 : accepted 27 (131072,[7,73,151,62983,92671],52) = true := by decide +kernel

  have c198 : accepted 27 (131072,[7,73,151,62983,92671,131071],69) = true := by decide +kernel

  have c199 : accepted 28 (92672,[7,73,151,62983,92671],52) = true :=
    joined (131071,1,17) c197 c198 (by decide +kernel)

  have c200 : accepted 29 (65408,[181,7,73,151,62983],43) = true :=
    joined (92671,181,9) c196 c199 (by decide +kernel)

  have c201 : accepted 29 (65408,[181,151,62983,65407],50) = true := by decide +kernel

  have c202 : accepted 30 (62984,[181,7,73,151,62983],43) = true :=
    joined (65407,511,7) c200 c201 (by decide +kernel)

  have c203 : accepted 31 (40544,[181,7,73,151,7873],40) = true :=
    joined (62983,7873,3) c195 c202 (by decide +kernel)

  have c204 : accepted 31 (40544,[73,151,7873,40543],45) = true := by decide +kernel

  have c205 : accepted 32 (7874,[181,7,73,151,7873],40) = true :=
    joined (40543,1267,5) c203 c204 (by decide +kernel)

  have c206 : accepted 33 (152,[181,7,31,73,127,151],39) = true :=
    joined (7873,3937,1) c194 c205 (by decide +kernel)

  have c207 : accepted 34 (128,[19,181,7,31,73,127],36) = true :=
    joined (151,19,3) c135 c206 (by decide +kernel)

  have c208 : accepted 35 (74,[19,181,7,31,73],29) = true :=
    joined (127,1,7) c4 c207 (by decide +kernel)

  have c209 : accepted 36 (62,[19,181,7,31,37],28) = true :=
    joined (73,37,1) c3 c208 (by decide +kernel)

  have c210 : accepted 34 (152,[19,181,7,37,61],29) = true := by decide +kernel

  have c211 : accepted 33 (224,[181,7,37,61,151],32) = true := by decide +kernel

  have c212 : accepted 31 (1784,[181,37,61,151,223],37) = true := by decide +kernel

  have c213 : accepted 29 (4832,[181,37,61,151,1783],40) = true := by decide +kernel

  have c214 : accepted 28 (9662,[181,37,61,1783,4831],45) = true := by decide +kernel

  have c215 : accepted 27 (131072,[181,37,61,1783,9661],46) = true := by decide +kernel

  have c216 : accepted 27 (131072,[181,37,61,1783,9661,131071],63) = true := by decide +kernel

  have c217 : accepted 28 (9662,[181,37,61,1783,9661],46) = true :=
    joined (131071,1,17) c215 c216 (by decide +kernel)

  have c218 : accepted 29 (4832,[181,37,61,1783,4831],45) = true :=
    joined (9661,4831,1) c214 c217 (by decide +kernel)

  have c219 : accepted 30 (4514,[181,37,61,151,1783],40) = true :=
    joined (4831,151,5) c213 c218 (by decide +kernel)

  have c220 : accepted 30 (4514,[181,151,1783,4513],41) = true := by decide +kernel

  have c221 : accepted 31 (1784,[181,37,61,151,1783],40) = true :=
    joined (4513,2257,1) c219 c220 (by decide +kernel)

  have c222 : accepted 32 (1448,[181,37,61,151,223],37) = true :=
    joined (1783,223,3) c212 c221 (by decide +kernel)

  have c223 : accepted 32 (1448,[37,61,151,223,1447],40) = true := by decide +kernel

  have c224 : accepted 33 (224,[181,37,61,151,223],37) = true :=
    joined (1447,181,3) c222 c223 (by decide +kernel)

  have c225 : accepted 34 (152,[181,7,37,61,151],32) = true :=
    joined (223,7,5) c211 c224 (by decide +kernel)

  have c226 : accepted 35 (128,[19,181,7,37,61],29) = true :=
    joined (151,19,3) c210 c225 (by decide +kernel)

  have c227 : accepted 33 (608,[19,181,7,37,61,127],36) = true := by decide +kernel

  have c228 : accepted 32 (854,[181,7,37,61,127,607],41) = true := by decide +kernel

  have c229 : accepted 32 (854,[181,37,127,607,853],42) = true := by decide +kernel

  have c230 : accepted 33 (608,[181,7,37,61,127,607],41) = true :=
    joined (853,427,1) c228 c229 (by decide +kernel)

  have c231 : accepted 34 (488,[19,181,7,37,61,127],36) = true :=
    joined (607,19,5) c227 c230 (by decide +kernel)

  have c232 : accepted 33 (608,[19,181,7,37,127,487],39) = true := by decide +kernel

  have c233 : accepted 31 (5792,[181,7,37,127,487,607],44) = true := by decide +kernel

  have c234 : accepted 29 (9398,[7,37,127,487,607,5791],49) = true := by decide +kernel

  have c235 : accepted 27 (18794,[7,487,607,5791,9397],50) = true := by decide +kernel

  have c236 : accepted 27 (18794,[7,487,607,5791,18793],51) = true := by decide +kernel

  have c237 : accepted 28 (15584,[7,487,607,5791,9397],50) = true :=
    joined (18793,9397,1) c235 c236 (by decide +kernel)

  have c238 : accepted 27 (18794,[7,607,5791,9397,15583],55) = true := by decide +kernel

  have c239 : accepted 26 (131072,[7,607,5791,15583,18793],56) = true := by decide +kernel

  have c240 : accepted 25 (150344,[7,607,5791,15583,18793,131071],73) = true := by decide +kernel

  have c241 : accepted 24 (524288,[7,607,5791,15583,131071,150343],76) = true := by decide +kernel

  have c242 : accepted 20 (1202744,[7,607,5791,15583,131071,150343,524287],95) = true := by decide +kernel

  have c243 : accepted 18 (1994624,[7,607,5791,15583,131071,524287,1202743],98) = true := by decide +kernel

  have c244 : accepted 17 (4194272,[7,607,5791,131071,524287,1202743,1994623],105) = true := by decide +kernel

  have c245 : accepted 17 (4194272,[7,607,5791,524287,1202743,1994623,4194271],110) = true := by decide +kernel

  have c246 : accepted 18 (1994624,[7,607,5791,131071,524287,1202743,1994623],105) = true :=
    joined (4194271,131071,5) c244 c245 (by decide +kernel)

  have c247 : accepted 19 (1834994,[7,607,5791,15583,131071,524287,1202743],98) = true :=
    joined (1994623,15583,7) c243 c246 (by decide +kernel)

  have c248 : accepted 19 (1834994,[607,5791,15583,524287,1202743,1834993],99) = true := by decide +kernel

  have c249 : accepted 20 (1202744,[7,607,5791,15583,131071,524287,1202743],98) = true :=
    joined (1834993,917497,1) c247 c248 (by decide +kernel)

  have c250 : accepted 21 (1048574,[7,607,5791,15583,131071,150343,524287],95) = true :=
    joined (1202743,150343,3) c242 c249 (by decide +kernel)

  have c251 : accepted 19 (1994624,[7,607,5791,15583,131071,150343,1048573],96) = true := by decide +kernel

  have c252 : accepted 18 (8419208,[7,607,5791,131071,150343,1048573,1994623],103) = true := by decide +kernel

  have c253 : accepted 18 (8419208,[607,5791,131071,1048573,1994623,8419207],106) = true := by decide +kernel

  have c254 : accepted 19 (1994624,[7,607,5791,131071,150343,1048573,1994623],103) = true :=
    joined (8419207,1052401,3) c252 c253 (by decide +kernel)

  have c255 : accepted 20 (1834994,[7,607,5791,15583,131071,150343,1048573],96) = true :=
    joined (1994623,15583,7) c251 c254 (by decide +kernel)

  have c256 : accepted 20 (1834994,[607,5791,15583,150343,1048573,1834993],97) = true := by decide +kernel

  have c257 : accepted 21 (1048574,[7,607,5791,15583,131071,150343,1048573],96) = true :=
    joined (1834993,917497,1) c255 c256 (by decide +kernel)

  have c258 : accepted 22 (917504,[7,607,5791,15583,131071,150343,524287],95) = true :=
    joined (1048573,524287,1) c250 c257 (by decide +kernel)

  have c259 : accepted 22 (917504,[607,5791,15583,131071,150343,524287,917503],112) = true := by decide +kernel

  have c260 : accepted 23 (872648,[7,607,5791,15583,131071,150343,524287],95) = true :=
    joined (917503,7,17) c258 c259 (by decide +kernel)

  have c261 : accepted 23 (872648,[607,5791,131071,150343,524287,872647],98) = true := by decide +kernel

  have c262 : accepted 24 (524288,[7,607,5791,15583,131071,150343,524287],95) = true :=
    joined (872647,109081,3) c260 c261 (by decide +kernel)

  have c263 : accepted 25 (150344,[7,607,5791,15583,131071,150343],76) = true :=
    joined (524287,1,19) c241 c262 (by decide +kernel)

  have c264 : accepted 26 (131072,[7,607,5791,15583,18793,131071],73) = true :=
    joined (150343,18793,3) c240 c263 (by decide +kernel)

  have c265 : accepted 27 (18794,[7,607,5791,15583,18793],56) = true :=
    joined (131071,1,17) c239 c264 (by decide +kernel)

  have c266 : accepted 28 (15584,[7,607,5791,9397,15583],55) = true :=
    joined (18793,9397,1) c238 c265 (by decide +kernel)

  have c267 : accepted 29 (9398,[7,487,607,5791,9397],50) = true :=
    joined (15583,487,5) c237 c266 (by decide +kernel)

  have c268 : accepted 30 (8288,[7,37,127,487,607,5791],49) = true :=
    joined (9397,4699,1) c234 c267 (by decide +kernel)

  have c269 : accepted 30 (8288,[127,487,607,5791,8287],54) = true := by decide +kernel

  have c270 : accepted 31 (5792,[7,37,127,487,607,5791],49) = true :=
    joined (8287,259,5) c268 c269 (by decide +kernel)

  have c271 : accepted 32 (3584,[181,7,37,127,487,607],44) = true :=
    joined (5791,181,5) c233 c270 (by decide +kernel)

  have c272 : accepted 29 (19424,[181,37,127,487,607,3583],53) = true := by decide +kernel

  have c273 : accepted 27 (28664,[181,37,127,487,3583,19423],58) = true := by decide +kernel

  have c274 : accepted 25 (37592,[181,37,127,487,19423,28663],61) = true := by decide +kernel

  have c275 : accepted 24 (75182,[181,487,19423,28663,37591],64) = true := by decide +kernel

  have c276 : accepted 24 (75182,[181,487,19423,28663,75181],65) = true := by decide +kernel

  have c277 : accepted 25 (37592,[181,487,19423,28663,37591],64) = true :=
    joined (75181,37591,1) c275 c276 (by decide +kernel)

  have c278 : accepted 26 (36038,[181,37,127,487,19423,28663],61) = true :=
    joined (37591,4699,3) c274 c277 (by decide +kernel)

  have c279 : accepted 26 (36038,[181,127,19423,28663,36037],62) = true := by decide +kernel

  have c280 : accepted 27 (28664,[181,37,127,487,19423,28663],61) = true :=
    joined (36037,18019,1) c278 c279 (by decide +kernel)

  have c281 : accepted 28 (23168,[181,37,127,487,3583,19423],58) = true :=
    joined (28663,3583,3) c273 c280 (by decide +kernel)

  have c282 : accepted 28 (23168,[37,127,487,3583,19423,23167],65) = true := by decide +kernel

  have c283 : accepted 29 (19424,[181,37,127,487,3583,19423],58) = true :=
    joined (23167,181,7) c281 c282 (by decide +kernel)

  have c284 : accepted 30 (15584,[181,37,127,487,607,3583],53) = true :=
    joined (19423,607,5) c272 c283 (by decide +kernel)

  have c285 : accepted 28 (23168,[181,37,127,607,3583,15583],58) = true := by decide +kernel

  have c286 : accepted 28 (23168,[37,127,607,3583,15583,23167],65) = true := by decide +kernel

  have c287 : accepted 29 (19424,[181,37,127,607,3583,15583],58) = true :=
    joined (23167,181,7) c285 c286 (by decide +kernel)

  have c288 : accepted 27 (131072,[181,37,127,3583,15583,19423],63) = true := by decide +kernel

  have c289 : accepted 26 (155384,[181,37,127,3583,15583,19423,131071],80) = true := by decide +kernel

  have c290 : accepted 24 (370688,[181,37,127,3583,15583,131071,155383],83) = true := by decide +kernel

  have c291 : accepted 23 (524288,[37,127,3583,15583,131071,155383,370687],94) = true := by decide +kernel

  have c292 : accepted 22 (1994624,[37,127,3583,15583,131071,155383,370687,524287],113) = true := by decide +kernel

  have c293 : accepted 21 (3640328,[37,127,3583,131071,155383,370687,524287,1994623],120) = true := by decide +kernel

  have c294 : accepted 21 (3640328,[37,131071,155383,370687,524287,1994623,3640327],123) = true := by decide +kernel

  have c295 : accepted 22 (1994624,[37,127,3583,131071,155383,370687,524287,1994623],120) = true :=
    joined (3640327,455041,3) c293 c294 (by decide +kernel)

  have c296 : accepted 23 (524288,[37,127,3583,15583,131071,155383,370687,524287],113) = true :=
    joined (1994623,15583,7) c292 c295 (by decide +kernel)

  have c297 : accepted 24 (370688,[37,127,3583,15583,131071,155383,370687],94) = true :=
    joined (524287,1,19) c291 c296 (by decide +kernel)

  have c298 : accepted 25 (265142,[181,37,127,3583,15583,131071,155383],83) = true :=
    joined (370687,181,11) c290 c297 (by decide +kernel)

  have c299 : accepted 25 (265142,[181,127,15583,131071,155383,265141],84) = true := by decide +kernel

  have c300 : accepted 26 (155384,[181,37,127,3583,15583,131071,155383],83) = true :=
    joined (265141,132571,1) c298 c299 (by decide +kernel)

  have c301 : accepted 27 (131072,[181,37,127,3583,15583,19423,131071],80) = true :=
    joined (155383,19423,3) c289 c300 (by decide +kernel)

  have c302 : accepted 28 (92672,[181,37,127,3583,15583,19423],63) = true :=
    joined (131071,1,17) c288 c301 (by decide +kernel)

  have c303 : accepted 27 (131072,[37,127,3583,15583,19423,92671],72) = true := by decide +kernel

  have c304 : accepted 24 (1994624,[37,127,3583,15583,19423,92671,131071],89) = true := by decide +kernel

  have c305 : accepted 23 (2965472,[37,127,3583,19423,92671,131071,1994623],96) = true := by decide +kernel

  have c306 : accepted 22 (4194272,[37,127,3583,19423,131071,1994623,2965471],101) = true := by decide +kernel

  have c307 : accepted 21 (33554168,[37,127,3583,19423,1994623,2965471,4194271],106) = true := by decide +kernel

  have c308 : accepted 19 (636452864,[37,127,3583,19423,1994623,2965471,33554167],109) = true := by decide +kernel

  have c309 : accepted 19 (636452864,[37,127,3583,1994623,2965471,33554167,636452863],124) = true := by decide +kernel

  have c310 : accepted 20 (315740288,[37,127,3583,19423,1994623,2965471,33554167],109) = true :=
    joined (636452863,19423,15) c308 c309 (by decide +kernel)

  have c311 : accepted 20 (315740288,[37,3583,1994623,2965471,33554167,315740287],116) = true := by decide +kernel

  have c312 : accepted 21 (33554168,[37,127,3583,19423,1994623,2965471,33554167],109) = true :=
    joined (315740287,2466721,7) c310 c311 (by decide +kernel)

  have c313 : accepted 22 (4194272,[37,127,3583,19423,1994623,2965471,4194271],106) = true :=
    joined (33554167,4194271,3) c307 c312 (by decide +kernel)

  have c314 : accepted 23 (2965472,[37,127,3583,19423,131071,1994623,2965471],101) = true :=
    joined (4194271,131071,5) c306 c313 (by decide +kernel)

  have c315 : accepted 24 (1994624,[37,127,3583,19423,92671,131071,1994623],96) = true :=
    joined (2965471,92671,5) c305 c314 (by decide +kernel)

  have c316 : accepted 25 (1437302,[37,127,3583,15583,19423,92671,131071],89) = true :=
    joined (1994623,15583,7) c304 c315 (by decide +kernel)

  have c317 : accepted 25 (1437302,[127,3583,15583,92671,131071,1437301],90) = true := by decide +kernel

  have c318 : accepted 26 (1060568,[37,127,3583,15583,19423,92671,131071],89) = true :=
    joined (1437301,718651,1) c316 c317 (by decide +kernel)

  have c319 : accepted 26 (1060568,[127,15583,19423,92671,131071,1060567],92) = true := by decide +kernel

  have c320 : accepted 27 (131072,[37,127,3583,15583,19423,92671,131071],89) = true :=
    joined (1060567,132571,3) c318 c319 (by decide +kernel)

  have c321 : accepted 28 (92672,[37,127,3583,15583,19423,92671],72) = true :=
    joined (131071,1,17) c303 c320 (by decide +kernel)

  have c322 : accepted 29 (19424,[181,37,127,3583,15583,19423],63) = true :=
    joined (92671,181,9) c302 c321 (by decide +kernel)

  have c323 : accepted 30 (15584,[181,37,127,607,3583,15583],58) = true :=
    joined (19423,607,5) c287 c322 (by decide +kernel)

  have c324 : accepted 31 (9398,[181,37,127,487,607,3583],53) = true :=
    joined (15583,487,5) c284 c323 (by decide +kernel)

  have c325 : accepted 31 (9398,[181,487,607,3583,9397],54) = true := by decide +kernel

  have c326 : accepted 32 (3584,[181,37,127,487,607,3583],53) = true :=
    joined (9397,4699,1) c324 c325 (by decide +kernel)

  have c327 : accepted 33 (608,[181,7,37,127,487,607],44) = true :=
    joined (3583,7,9) c271 c326 (by decide +kernel)

  have c328 : accepted 34 (488,[19,181,7,37,127,487],39) = true :=
    joined (607,19,5) c232 c327 (by decide +kernel)

  have c329 : accepted 35 (128,[19,181,7,37,61,127],36) = true :=
    joined (487,61,3) c231 c328 (by decide +kernel)

  have c330 : accepted 36 (62,[19,181,7,37,61],29) = true :=
    joined (127,1,7) c226 c329 (by decide +kernel)

  have c331 : accepted 37 (38,[19,181,7,31,37],28) = true :=
    joined (61,31,1) c209 c330 (by decide +kernel)

  have c332 : accepted 38 (32,[19,19,181,7,31],27) = true :=
    joined (37,19,1) c2 c331 (by decide +kernel)

  have c333 : accepted 39 (14,[19,19,181,7],22) = true :=
    joined (31,1,5) c1 c332 (by decide +kernel)

  have c334 : accepted 39 (14,[19,19,181,13],23) = true := by decide +kernel

  have c335 : accepted 40 (8,[19,19,181,7],22) = true :=
    joined (13,7,1) c333 c334 (by decide +kernel)

  have c336 : accepted 41 (6,[19,19,181],19) = true :=
    joined (7,1,3) c0 c335 (by decide +kernel)
  exact c336

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem square_excluded {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(19^2*181^2 : ℕ)) :
    (∏ q ∈ (2^a*(19^2*181^2 : ℕ)).primeFactors, (1+q^(2^a*(19^2*181^2 : ℕ)).factorization q)) *
        (∏ p ∈ S, (1+p)) ≠ (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S,p) := by
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let buckets : Array ℕ := #[
    491363, 37261057798822863275694019, 1363265304310482825456210144265991, 62930973971, 20621265648227, 224928265821771583, 28926832215763, 16657602944537892293054412841,
    9635935302027976004461, 12615534671928861381833599, 125785846364016312113, 36726526382879941813, 46697412258487897, 70717034942662206847259533409, 2314562150594069, 172961575311379291193,
    131213437927414100171, 1595054599072508771, 1712050664174016541249659401, 117638682820516427, 1215699069012717539493432002238449, 136439129281183672892477, 1440113831164199773, 15094948554162608847304164217070969,
    518210882724948265111219, 6453797729543641181, 63351411159597587149644919326842869, 177975991553251482551, 331046122511413, 1663749706984431525882373, 9770366022251, 449826465501924566937941,
    2581246162049, 2826465623296721392201, 2415867418880135852772263, 5553467872286511365692151, 21237042575294773860251106662663, 2172284284324635521, 23817962188633812542076203399, 53647348764073,
    1545380138393045179493189321155956829, 14217342613349, 981454135867808917427, 512992641279570859983553768711, 4975177438499, 17559187496052103335419023959171338699, 112189391792216103082557369239, 19447807088164283776499,
    2173308089764169741, 261519063118712976731837793687312585503, 15299171216185184976551205928455017, 7679527647721911167, 250239238694629838748751497171090208319669633, 250380302274122823136729, 247126861193906383903364376594709, 493666360752450549724453,
    5613661899545998693, 378969765264347, 1031022430786653160355099202321715922579, 6994854831967010320361081, 59688211919251562850186777775195289, 348197589837285041406788099601863564022386111099, 34147541157351551071314082692329, 799583220722519,
    12869820444571594554316554460436347, 111557118733, 1592424922495664470077712494607, 6003897083461, 20166858589, 25582665376631628352386059, 5219014069449542671073, 17587685103977293807,
    17969106098545843, 2866549723, 17416303088118309960831341, 32221163415911, 690709694239770142397, 49621570524201369085147783211, 456921139698232383977729639, 436565462937211,
    222700672185451255680907866447161, 29569022670877339968344005452577289, 14887442587619567894244313, 240253534583960281, 9030999478860880892263577830388179691, 72278607210615202236214339493293, 29319193055033908781356813025178229, 199883,
    392500625729556397, 101170362870629787409, 1184138634185129865413529320320333, 69476774456900811474950133677923, 9099461711856997625894011848737, 153091449569197, 82775816179530986639524646269810644723248723507607342116202001283590181, 326900174205855388830487,
    95021316149, 60179708779, 1227182691493841, 25685594217361291, 51891231470535282082484470540885702654038721, 2486384990945813, 5183414060378311496481481, 980813481367367707,
    75107440841596864821431, 16963064848334897508151686229, 15103688151956969113437628391, 59102305179494168725909265407033, 80798724734385424151392209884923, 133031557860050676388043171290949, 119414700771089, 125849880278918910019255793,
    142236744255832712882434747, 4964443740016981400632497165540061661, 6954260662694677425406554471709, 17987608496098667749249, 5695157932094809001, 4615658131290867991153, 17585144338327347092889811056496470855125993, 141926084333506901,
    9846290313026711408824405937244553197116765793843542333577401, 432047848432229420830761204159046774526839, 8725121213337351813587674988334161635461583, 25863543954004870200706857955303012151441, 19590446912215723698658149801383958239579183619723414594113, 35066923747641305011382975011, 7577710380271477893564095464635318661563410686816771974135562675209115855907091489482857028595316262483913989384685507955506439855905111032029060746398517104895350965931208328667681533348025441318974360471334602960754934727848237424523628159937461357505753678924924821021548851577606684826950022122748559388091195573060917980511655134279174601413946040010949766177887722762737672560752300572246716022579633
  ]
  let hint (q : ℕ) : ℕ :=
    if q = 9271 then 73 else
    if q = 13207 then 47 else
    if q = 13393 then 59 else
    if q = 495553 then 277 else
    if q = 2885960191 then 89 else
    q.gcd (buckets[q % 127]?.getD 1)
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step :=
    if 2*den s ≤ 2^s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool :=
    Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let initial : St := (6,[19,19,181],19)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let initialKnown : Finset ℕ := {3,5,8191,16381}
  let core : ℕ := 19^2*181^2
  let coreSum : ℕ := (1+19^2)*(1+181^2)
  let Balance (a : ℕ) (S : Finset ℕ) : Prop :=
    (2^a+1)*coreSum*(∏ p ∈ S,(p+1)) = 2^(a+1)*core*(∏ p ∈ S,p)
  have checked_initial : accepted 41 initial = true := fixedCoreChunk

  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring

  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)


  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))

  have cutoff_le {s : St} {p : ℕ} (hs : s.1 ≤ p)
      (hp : 2^s.2.2 < p*(2*den s - 2^s.2.2))
      (hden : 2^s.2.2 < 2*den s) : cutoff s ≤ p := by
    apply max_le hs
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hden)).mpr hp)


  have below_spec {s : St} {m : ℕ} (h : below s m = true) :
      m < scale ∧
      (2:ℚ)^s.2.2 * ((2:ℚ)^64+1) / ((den s : ℚ) * (2:ℚ)^64) <
        2 * (1 - (m:ℚ)/(scale:ℚ)) := by
    have hn : 2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m) := of_decide_eq_true h
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at hn
      omega
    have hd : 0 < den s := by
      by_contra! hz
      have hz' : den s = 0 := by omega
      rw [hz',mul_zero,zero_mul] at hn
      omega
    have hsq : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    have hdq : (0:ℚ) < (den s:ℚ) := by exact_mod_cast hd
    have hq : (2:ℚ)^s.2.2*((2:ℚ)^64+1)*(scale:ℚ) <
        (2:ℚ)^65*(den s:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have hcast : ((2^s.2.2*(2^64+1)*scale : ℕ):ℚ) <
          ((2^65*den s*(scale-m) : ℕ):ℚ) := by exact_mod_cast hn
      push_cast [Nat.cast_sub hm.le] at hcast
      exact hcast
    refine ⟨hm, ?_⟩
    have aux : (2:ℚ)^s.2.2*((2:ℚ)^64+1) / ((den s:ℚ)*(2:ℚ)^64) <
        (2*((scale:ℚ)-(m:ℚ)))/(scale:ℚ) := by
      apply (div_lt_div_iff₀ (mul_pos hdq (by positivity)) hsq).mpr
      exact hq.trans_eq (by ring)
    have eq : (2*((scale:ℚ)-(m:ℚ)))/(scale:ℚ) = 2*(1-(m:ℚ)/(scale:ℚ)) := by
      field_simp [hsq.ne'] <;> ring
    exact aux.trans_eq eq

  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a

  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]

  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _

  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr

  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 :=
    lowerWalk_hit L _ v _ hr ⟨e,rfl⟩

  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)

  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p :=
    lowerWalk_floor L p v _ _ (by omega) hv

  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)

  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          simpa [List.find?,hz] using hf

  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩

  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x

  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)

  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx

  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩

  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩

  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)

  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr

  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr

  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs

  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this

  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simpa only [he] using hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw


  /- A divisor of a prime-list product occurs in the executable enumeration.
  The selected entries, in their original order, also witness it as an actual
  sublist product. -/
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simpa [hprod], ?_⟩
        · first | exact .cons_cons p hS | exact .cons₂ p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)

  /- Seven consecutive exponents starting at the validator's first dyadic
  value cover the entire inclusive interval [N,64*N]. This also works when
  `N / t = 0`, where the first permitted exponent is one. -/
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩

  /- Even an untrusted proposed factor is safe when the checker itself
  verifies both strict bounds and tests the remainder. -/
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    simp [proper, h]

  /- The congruence test is forced for a prime root when the donor product
  has no factor three. It may not be applied on the strength of primality
  alone. -/
  have residue_of_form {q b t D : ℕ} (hq : Nat.Prime q) (hlarge : 3 < q)
      (hform : q+1 = 2^b*t) (hd : t ∣ D) (hthree : ¬3 ∣ D) : q % 3 = 1 := by
    have hnot0 : q % 3 ≠ 0 := by
      intro hz
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hz)
        (by decide : 2 ≤ 3) hlarge hq
    have hnot2 : q % 3 ≠ 2 := by
      intro hz
      have hs : 3 ∣ q+1 := Nat.dvd_of_mod_eq_zero (by omega)
      rw [hform] at hs
      rcases Nat.prime_three.dvd_mul.mp hs with hpow | ht
      · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)
      · exact hthree (ht.trans hd)
    omega

  /- These are the fixed arithmetic restrictions applied before the
  small-modulus and factor-hint tests in the validator. -/
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381

  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : small.any (proper q) = false := by
      simp [small, List.any_cons, proper_prime hq]
    have hc : decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧
        q ≠ 8191 ∧ q ≠ 16381) = true := decide_eq_true he
    simp [screen, hc, hany, proper_prime hq]

  /- Both endpoints are included. The fast test on the whole row only
  discards rows whose least allowed dyadic value already exceeds the cap. -/
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]

  /- The exact canonical triple for every eligible true root is present.
  A pure root (`t = 1`) is also covered by `mem_row_of_form` directly,
  without consulting the list of mixed hits. -/
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩

  /- Subset multiplication preserves every multiplicatively closed property
  of the donor tokens. This covers positivity and exclusion of the prime two. -/
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)

  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj

  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩

  /- Even a retained composite record has the canonical values of both
  fields for its numerical q. The proof needs odd donor tokens only. -/
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm

  have residual_le (R : Finset ℕ) :
      (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := by
    exact Finset.prod_le_prod' (fun p _ => Nat.le_succ p)

  /- Remove the positive surplus 1 in the binary factor before estimating
  any individual residual factor. -/
  have state_strict {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) :
      2^s.2.2*(∏ p ∈ R, (p+1)) < 2*den s*(∏ p ∈ R, p) := by
    have hpos : 0 < 2^s.2.2*(∏ p ∈ R, (p+1)) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Finset.prod_pos (fun p _ => Nat.succ_pos p))
    have hsmall : 2^a*(2^s.2.2*(∏ p ∈ R, (p+1))) <
        2^a*(2*den s*(∏ p ∈ R, p)) := calc
      _ < (2^a+1)*(2^s.2.2*(∏ p ∈ R, (p+1))) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
      _ = (2^a+1)*2^s.2.2*(∏ p ∈ R, (p+1)) := by ac_rfl
      _ = 5*2^(a+1)*s.2.1.prod*(∏ p ∈ R, p) := E
      _ = _ := by
        rw [pow_succ (2:ℕ) a]
        change 5*(2^a*2)*s.2.1.prod*(∏ p ∈ R, p) =
          2^a*(2*(5*s.2.1.prod)*(∏ p ∈ R, p))
        ac_rfl
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left (2^a) h)) hsmall

  /- The validator's overfull branch rejects an impossible state. -/
  have not_above {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) : 2^s.2.2 < 2*den s := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) (state_strict (s:=s) E)

  /- Every residual prime obeys the integer cutoff used by the validator. -/
  have state_cutoff_le {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R, s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := by
    intro p hp
    have hg := not_above (s:=s) E
    have he := state_strict (s:=s) E
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at he
    have hfactor : 2^s.2.2*(p+1) < 2*den s*p := by
      by_contra! h
      apply (not_lt_of_ge ?_) he
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul h (residual_le (R.erase p))
    have hgap : 0 < 2*den s - 2^s.2.2 := by omega
    have hadd : 2^s.2.2 + (2*den s-2^s.2.2) = 2*den s := by omega
    have hnum : 2^s.2.2*p + 2^s.2.2 <
        2^s.2.2*p + (2*den s-2^s.2.2)*p := calc
      _ = 2^s.2.2*(p+1) := by ring
      _ < 2*den s*p := hfactor
      _ = _ := by rw [← Nat.add_mul, hadd]
    have hmono : 2^s.2.2 < p*(2*den s-2^s.2.2) := by
      rw [Nat.mul_comm p]; omega
    have hdiv := (Nat.div_lt_iff_lt_mul hgap).mpr hmono
    exact max_le (hN p hp) (by omega)

  /- The known factor including the maximal binary correction. -/
  let upper (s : St) : ℚ :=
    (1+1/(2:ℚ)^64)*(2:ℚ)^s.2.2/(den s:ℚ)

  have upper_nonneg (s : St) : 0 ≤ upper s := by
    dsimp only [upper]
    positivity

  /- This is precisely the expression returned by the discrete comparison
  in below_spec. -/
  have upper_eq_quotient (s : St) :
      upper s = (2:ℚ)^s.2.2*((2:ℚ)^64+1)/((den s:ℚ)*(2:ℚ)^64) := by
    dsimp only [upper]
    by_cases hd : (den s:ℚ) = 0
    · simp [hd]
    · field_simp [hd] <;> ring

  /- Exact rational abundance at the current exponent. -/
  have state_index {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
      (hD : 0 < s.2.1.prod) :
      ((1+1/(2:ℚ)^a)*(2:ℚ)^s.2.2/(den s:ℚ)) *
        (∏ p ∈ R, (1+1/(p:ℚ))) = 2 := by
    change (2^a+1)*2^s.2.2*(∏ p ∈ R, (p+1)) = 5*2^(a+1)*s.2.1.prod*(∏ p ∈ R, p) at E
    have hcast : ((2:ℚ)^a+1)*(2:ℚ)^s.2.2*(∏ p ∈ R, ((p:ℚ)+1)) =
        5*(2:ℚ)^(a+1)*(s.2.1.prod:ℚ)*(∏ p ∈ R, (p:ℚ)) := by
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
        Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) E
    rw [pow_succ (2:ℚ) a] at hcast
    have hprod : (0:ℚ) < (∏ p ∈ R, (p:ℚ)) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hR p hp
    have hbody : (∏ p ∈ R, (1+1/(p:ℚ))) =
        (∏ p ∈ R, ((p:ℚ)+1))/(∏ p ∈ R, (p:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (hR p hp).ne'
      field_simp [hp0] <;> ring
    have hd : (s.2.1.prod:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have ha : (2:ℚ)^a ≠ 0 := by positivity
    have hden : (den s:ℚ) = 5*(s.2.1.prod:ℚ) := by
      simp only [den,Nat.cast_mul,Nat.cast_ofNat]
    rw [hbody,hden]
    field_simp [hprod.ne',hd,ha] <;> linear_combination hcast

  /- The exact state supplies the lower bound demanded by reject_node. -/
  have state_upper {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
      (hD : 0 < s.2.1.prod) (ha : 64 ≤ a) :
      (2:ℚ) ≤ upper s * ∏ p ∈ R, (1+1/(p:ℚ)) := by
    have hle := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^64)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
    have hfixed : (1+1/(2:ℚ)^a)*(2:ℚ)^s.2.2/(den s:ℚ) ≤ upper s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hle)
        (by positivity)) (by positivity)
    exact (state_index (s:=s) E hR hD).symm.le.trans (mul_le_mul_of_nonneg_right hfixed
      (Finset.prod_nonneg (fun _ _ => by positivity)))

  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))

  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := by
        simpa only [pow_one] using ha.factorization_pow 1
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]

  /- Sum a list of costs by donor value. The finite set may be any larger
  support and repeated entries of the list are retained. -/
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [List.count_cons, Nat.add_mul, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]

  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) hc
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)

  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))

  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]

  /- The deficit test's mass is an upper bound for the actual canonical
  roots, also when a donor such as 19 occurs more than once in the ledger. -/
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      simpa only [ho, mul_one] using (hform q hr).2.2
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by simp only [totalCost, Nat.cast_add, add_div]

  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)

  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))

  have donor_pos {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R) :
      0 < s.2.1.prod :=
    list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)

  have cutoff_six {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R) :
      6 ≤ cutoff s :=
    M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)

  have covered {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi

  /- The first numerical candidate is at most every residual prime. For a
  non-root prime the argument first descends to the least residual root. -/
  have first_le_residual {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega

  have empty_window {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))

  have skip_model {a k : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1) : Model a (skip s k) R :=
    ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩

  have jump_model {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model a (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)

  /- An odd prime divisor of an odd prime's successor is strictly smaller.
  Consequently a genuine candidate at the numerical floor is a root. -/
  have first_is_root {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega

  have present_model {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model a (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_exact M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (by simpa only [← hcan.1] using hsplit)
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 6 ≤ v.1+1
      omega

  have fork_model {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model a (skip s v.1) R ∨ Model a (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega

  /- The only additional input to the whole one-node interpretation is the
  analytic deficient-node lemma. -/
  have step_model {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model a v R
      | .inr (.inr (h,v,w)) => Model a v R ∨ Model a w (R.erase h.1) := by
    have habove := not_le_of_gt (not_above (s:=s) M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp [step, habove, hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp [step, habove, hd, hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp [step, habove, hd, hf]
        simpa only [hs] using fork_model M hf

  /- Interpret every constructor of the executable step on a realization. -/
  have move {a : ℕ} (ha : 64 ≤ a) (s : St)
      (hs : ∃ R : Finset ℕ, Model a s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model a v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model a v R) ∨ (∃ R : Finset ℕ, Model a w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro low
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      obtain ⟨hscale,hchk⟩ := below_spec low
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      apply Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (upper_nonneg s)
        (state_upper (s:=s) M.1 (fun p hp => (M.2.2.1 p hp).1.pos) (donor_pos M) ha)
        hmass
      · exact (div_lt_one hspos).mpr (by exact_mod_cast hscale)
      · rw [upper_eq_quotient]
        exact hchk)
    cases he : step s with
    | inl _ => simpa only [he] using sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model a v R ∨ Model a w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)

  /- An accepted finite tree has no mathematical realization. -/
  have accepted_impossible {a fuel : ℕ} {s : St} {R : Finset ℕ}
      (ha : 64 ≤ a) (checked : accepted fuel s = true) (M : Model a s R) : False :=
    accepted_sound (fun s => ∃ R : Finset ℕ, Model a s R) (move ha)
      fuel s checked ⟨R,M⟩

  /- Every putative perfect configuration in the remaining residue class
  realizes the literal initial state of the executable. -/
  have initial_model {a : ℕ} {S : Finset ℕ}
      (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
      (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : Balance a S)
      (ha : a%4=2) :
      Model a initial (S \ initialKnown) := by
    let R := S \ initialKnown
    obtain ⟨_,hc,hb⟩ := Core19181Capacity.initial (fun p h => (hp p h).1) ha E
    have h19 : 19 ∉ S := fun h => hout 19 h (by decide)
    have h181 : 181 ∉ S := fun h => hout 181 h (by decide)
    have hel := Core19181Capacity.initial_screen hp h19 h181 hc
    have hd : initial.2.1.prod = 19^2*181 := by decide
    have hmem {p : ℕ} (h : p ∈ initial.2.1) : p=19 ∨ p=181 := by
      change p ∈ ([19,19,181] : List ℕ) at h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · simp at h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change StateBalance a 19 initial.2.1.prod R
      rw [hd]
      exact hb
    · rw [hd]
      exact hc
    · intro p h
      exact hp p (Finset.mem_sdiff.mp h).1
    · intro p h
      rcases hmem h with rfl|rfl <;> decide
    · intro p h hr
      exact hout p (Finset.mem_sdiff.mp hr).1 (by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem h)
    · exact hel
    · intro p h
      change 6 ≤ p
      exact (show 6 ≤ 7 by decide).trans (hel p h).1
    · decide
    · exact Core19181.node_unique (F:=initialKnown) hp hout E

  /- All residues and all positive exponents are covered, conditional only
  on the independent numerical certificate for the initial state. -/
  have balance_impossible {fuel a : ℕ} {S : Finset ℕ}
      (checked : accepted fuel initial = true) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
      (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : Balance a S) : False := by
    by_cases ha : a%4=2
    · exact accepted_impossible (Core19181.large_exponent hp E ha) checked (initial_model hp hout E ha)
    · apply Core19181.OtherResidues.excluded hp hout E
      by_cases hm : a%2=1
      · exact Or.inl (Nat.odd_iff.mpr hm)
      · exact Or.inr (by omega)

  /- Original arithmetic predicate in R2.H2, before factoring its
  core-product term. A positive exponent is already enough. -/
  have test_impossible {fuel a : ℕ} {S : Finset ℕ}
      (checked : accepted fuel initial = true) (ha : 0 < a)
      (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*core)
      (E : (∏ q ∈ (2^a*core).primeFactors,
          (1+q^(2^a*core).factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*core))*(∏ p ∈ S,p)) : False := by
    have h2 : 2 ∣ 2^a*core := (dvd_pow_self 2 ha.ne').mul_right _
    have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
      ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
    have hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ) := by
      intro p hm hx
      have hd : p ∣ core := by
        rcases Finset.mem_insert.mp hx with rfl|hh
        · decide
        · rw [Finset.mem_singleton.mp hh]
          decide
      exact (hp p hm).2 (hd.mul_left _)
    have hs : (∏ q ∈ core.primeFactors, (1+q^core.factorization q)) =
        coreSum := by decide +kernel
    rw [Core19181.sigma_power_two_times (c:=core) ha (Nat.odd_iff.mpr (by decide)) (by decide),hs] at E
    have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
      Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
    rw [eprod] at E
    apply balance_impossible checked hps hout
    change (2^a+1)*coreSum*(∏ p ∈ S, (p+1)) = 2^(a+1)*core*(∏ p ∈ S, p)
    calc
      _ = (2*(2^a*core))*(∏ p ∈ S,p) := E
      _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

  exact test_impossible checked_initial ha hp

theorem excluded_unitary_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ (19^2*181^2 : ℕ) := by
  intro hc
  by_cases hsmall : n.factorization 2 < 5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hsmall with rfl|rfl|rfl <;>
      revert hc <;> decide +kernel
  · have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
    dsimp only at h
    rw [hc] at h
    obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
    exact square_excluded (by omega : 0 < n.factorization 2) hp E

theorem R2_test_set_empty :
    {a : ℕ |
      let b := 2^a*(19^2*181^2 : ℕ)
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)} = ∅ := by
  ext a
  constructor
  · rintro ⟨ha,S,_,_,hp,E⟩
    exact (square_excluded (by omega : 0<a) hp E).elim
  · simp

end Core19181Packed

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
      {a : ℕ |
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ¬ (k = 2 ∧ h = 2) →
    let c := 19^k*181^h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Section 10 of [@ubuwaits's original proof](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L766-L797)
excludes the square core using supporting Lean lemmas and finite Python
computations. This independent Lean verification checks the finite search
and its number-theoretic interpretation before splitting the remaining cores. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro outside inside c ho powerful
  by_cases hf : ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h
  · obtain ⟨k,h,hk,hh,rfl⟩ := hf
    by_cases square : k = 2 ∧ h = 2
    · obtain ⟨rfl,rfl⟩ := square
      apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
      rintro a ⟨ha,S,_,_,hp,E⟩
      exact (Core19181Packed.square_excluded (by omega : 0 < a) hp E).elim
    · exact inside k h hk hh square
  · exact outside c ho powerful hf

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7
