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


/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (19^2*181^2 : ℕ).primeFactors, (1+q^(19^2*181^2 : ℕ).factorization q)) = ((1+19^2)*(1+181^2) : ℕ) := by
  change (∏ q ∈ (19^2*181^2 : ℕ).primeFactors, (1+q^(19^2*181^2 : ℕ).factorization q)) =
    (1+19^2)*(1+181^2)
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have h19 : (19:ℕ)^2 ≠ 0 := by decide
  have h181 : (181:ℕ)^2 ≠ 0 := by decide
  have hs : (19^2*181^2 : ℕ).primeFactors = ({19,181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h19 h181, Nat.primeFactors_prime_pow (by decide) p19,
      Nat.primeFactors_prime_pow (by decide) p181, Finset.singleton_union]
  have hf : (19^2*181^2 : ℕ).factorization =
      Finsupp.single 19 2 + Finsupp.single 181 2 := by
    rw [Nat.factorization_mul h19 h181,p19.factorization_pow,p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19:ℕ)≠181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19:ℕ) ≠ 181), if_neg (by decide : (181:ℕ) ≠ 19), add_zero,zero_add]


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
  · have h := fromSeed 109 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 397 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    have h := shift 199 (by decide) (by decide) (by decide) 397 h (by decide)
    exact bad5 199 h (by decide)
  · have h := fromSeed 53 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 53 h (by decide) (by decide)
  · have h := fromSeed 41 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 137 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 137 h (by decide) (by decide)
  · have h := fromSeed 229 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 229 h (by decide)
  · have h := fromSeed 29 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 29 h (by decide) (by decide)
  · have h := fromSeed 1013 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 1013 h (by decide) (by decide)
  · have h := fromSeed 41 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 41 h (by decide) (by decide)
  · have h := fromSeed 109 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad5 109 h (by decide)
  · have h := fromSeed 107367629 prime_107367629 (by decide) (by decide) (by rw [ha']; decide +kernel)
    exact bad3 107367629 h (by decide) (by decide)
  · have h := fromSeed 8681 (by norm_num) (by decide) (by decide) (by rw [ha']; decide +kernel)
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
  rw [sigma_power_two_times ha0 (Nat.odd_iff.mpr (by decide)) (by decide), core_sum_eq] at E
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
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 72857986653)
  calc
    _ = (2^a+1)*((1+19^2)*(1+181^2))*((∏ p ∈ R, (p+1))*3220832256) := by ring
    _ = 2^(a+1)*(19^2*181^2)*((∏ p ∈ R, p)*2012651565) := E
    _ = _ := by ring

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
      else if d=31 then 247 else if d=37 then 73 else 487 : ℕ) ≤ q.val := by
  intro u hlo hmod hp d hd hdiv
  let q := u.val
  change 62 ≤ q at hlo
  change q % 3 = 1 at hmod
  change Nat.Prime q at hp
  change d ∣ q+1 at hdiv
  have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h121 : q ≠ 121 := fun h => (by decide : ¬Nat.Prime 121) (h ▸ hp)
  have h361 : q ≠ 361 := fun h => (by decide : ¬Nat.Prime 361) (h ▸ hp)
  obtain ⟨k,hk⟩ := hdiv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;>
    norm_num <;> change _ ≤ q <;> omega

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
        have hpow : 1024 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < 2) hn
        omega
      have hqpr := hp q hq
      have heq : q=2^b-1 := by omega
      rw [heq] at hlo hhi hqpr ⊢
      exact (by decide +kernel : ∀ i : Fin 10, 62 ≤ 2^i.val-1 → 2^i.val-1 ≤ 1022 →
        (2^i.val-1).Prime → 2^i.val-1 ∈ ({127}:Finset ℕ)) ⟨b,h10⟩ hlo hhi hqpr)
  rw [Finset.sum_singleton] at h
  convert h using 1
  norm_num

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
  have donor_subset : donors X ⊆ ({19,181} : Finset ℕ) ∪ small := by
    intro p h
    rcases Finset.mem_union.mp h with hm | hm
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (hXs (Finset.mem_filter.mp hm).1)
  have hcapS : (∏ q ∈ S, oddPart q) ∣ core * ∏ q ∈ S, q := Core19181Capacity.capacity_of_balance E
  have count (p : ℕ) (hm : p ∈ donors X) : (M.filter (fun q => label q=p)).card ≤ cap p := by
    have hpr := (donor_data p (donor_subset hm)).1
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
      have h : (1:ℚ) < floorFor p := by exact_mod_cast (donor_data p (donor_subset hm)).2.1
      exact div_nonneg (by norm_num) (by linarith)) (fun q hq => by
      have hr := rootR (hM hq)
      have h := min_donor (hmin hr) (hmod hr) (hp q (hRS hr)).1 (donor_subset (lab q hq)) (div q)
      have hp : (1:ℚ) < floorFor (label q) := by exact_mod_cast (donor_data _ (donor_subset (lab q hq))).2.1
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
theorem checkedRowCatalog :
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
  let rowsAt (i : ℕ) : List (ℕ × ℕ × List ℕ) :=
    if i < 125 then
      if i < 62 then
        if i < 31 then
          if i < 15 then
            if i < 7 then
              if i < 3 then
                if i < 1 then
                  []
                else
                  if i < 2 then [(1,57,[3,5,7,17,19,31]),(76693051,7,[]),(1328171521,3,[3]),(11838667,1,[])] else [(260045791,11,[5,9,11]),(33672907,2,[]),(27487845079,7,[1]),(9876601,4,[]),(55689121,4,[]),(337434869281,1,[]),(23995351,1,[]),(17048999874541,1,[1]),(11377845125011,1,[1])]
              else
                if i < 5 then
                  if i < 4 then [(45965131,5,[]),(1709804579941,4,[]),(54975690157,9,[1])] else [(2263,14,[]),(94154371,8,[1,3,7]),(18829,9,[1,9]),(8287,13,[1]),(438889819,5,[3]),(252259,3,[])]
                else
                  if i < 6 then [(588587977,4,[]),(21804877,4,[]),(14399687779,7,[1]),(11399923,1,[]),(554171359,1,[1]),(74803,1,[]),(1108813087,6,[])] else [(287401,7,[1]),(5110458649,7,[1]),(7074943,13,[]),(1052449,6,[3]),(2391283,2,[]),(47068201471,7,[]),(10220910013,9,[3]),(188276863,9,[7])]
            else
              if i < 11 then
                if i < 9 then
                  if i < 8 then [(7,38,[1,5,9,17,21,29]),(16573,22,[]),(5313259873,13,[]),(188308741,13,[3,7]),(536851357,3,[]),(37657,11,[]),(1009027,1,[])] else [(259,13,[5,7,9]),(712597,5,[]),(32505763,8,[]),(146454241,5,[]),(16642871017,3,[]),(7457468287,7,[]),(5091844993,8,[3]),(302668609,1,[]),(1032053023,1,[])]
                else
                  if i < 10 then [(511,18,[1,7,9,11,15]),(2748961,5,[]),(898517761,6,[]),(28799375557,8,[])] else [(67353601,5,[]),(113770027,3,[]),(68718952447,6,[]),(7164657211,1,[]),(180524983,6,[]),(646631948161,2,[])]
              else
                if i < 13 then
                  if i < 12 then [(1210736161,10,[]),(1769059,6,[]),(574801,13,[1]),(10220917297,7,[5]),(142572781561,4,[1])] else [(1267,14,[5]),(32893,6,[]),(10330921,8,[5]),(57598343233,1,[]),(962064285703,6,[])]
                else
                  if i < 14 then [(4063201,17,[1]),(23724031,12,[1,9]),(22574953,3,[]),(13,13,[3,7]),(54229,2,[1]),(150613,1,[])] else [(155383,39,[15,35]),(1433977,15,[5,9]),(857179,10,[]),(2747209,9,[3]),(8701933,6,[])]
          else
            if i < 23 then
              if i < 19 then
                if i < 17 then
                  if i < 16 then [(11491297,4,[1]),(27430801,8,[5])] else [(5749171,22,[]),(9961453,9,[7])]
                else
                  if i < 18 then [(2299177,15,[5,13]),(65779,10,[3]),(274921321,6,[1]),(18848611,5,[]),(2527,1,[]),(1021,6,[3]),(294691,3,[3]),(4252410391,6,[])] else [(5791,33,[3,13,15,21]),(11342959,14,[7]),(13958881,9,[3]),(7340011,8,[]),(160909,7,[1]),(3758067649,6,[]),(63831577,4,[]),(233044231,3,[3]),(373793591263,7,[7])]
              else
                if i < 21 then
                  if i < 20 then [(19,28,[1,3,5,21]),(233699593,14,[7]),(90290743,13,[]),(636483811,10,[]),(8123383,9,[]),(33151,6,[1,3]),(325878151849,1,[]),(699946651,1,[1])] else [(1777,7,[]),(129787,4,[]),(1714099,1,[])]
                else
                  if i < 22 then [(19733641,21,[]),(15583,31,[7,31]),(1073733343,14,[]),(1149601,18,[3,11]),(2483008987,9,[]),(348895543,2,[]),(182115079,8,[]),(2830297,9,[5]),(66641023,12,[11]),(321055247677441,9,[3]),(55684873,1,[])] else [(1227091081,3,[1]),(1470889891,3,[1]),(116523007,10,[]),(170024497207,8,[1]),(148305631,6,[])]
            else
              if i < 27 then
                if i < 25 then
                  if i < 24 then [(162169,20,[19]),(73801051,15,[13]),(277083943,3,[]),(33285611521,2,[]),(323773421473,2,[])] else [(28124323,17,[]),(576571,25,[13,15]),(39728133691,6,[]),(730144717,15,[5]),(156766306231,4,[1]),(7244710663,13,[7,11]),(233044237,6,[])]
                else
                  if i < 26 then [(47448061,13,[7,11]),(81465286921,5,[]),(9816728497,4,[1]),(446655529,4,[]),(8126401,16,[1]),(139231231,6,[]),(31651,1,[]),(150679352671,1,[]),(2042479393,1,[])] else [(1783,31,[7]),(13715419,11,[9]),(24103551361,4,[]),(28442593,1,[]),(3631927099836289,5,[]),(80264246149,2,[]),(14399590663,6,[])]
              else
                if i < 29 then
                  if i < 28 then [(735457,7,[1]),(131551,12,[1,7]),(255327769,2,[]),(16926615241,5,[]),(1440555793,3,[3]),(9864800521,3,[1,3]),(42178934089,1,[])] else [(15841,8,[5]),(39460947709,5,[1,5]),(272730423169,3,[]),(36613147,2,[]),(1032928531,1,[]),(10183226401,6,[5]),(154393,1,[])]
                else
                  if i < 30 then [(4860608503,14,[]),(69505384411,4,[]),(23269429921,7,[5]),(44707,1,[1]),(738800172511,2,[])] else [(3498217,15,[1]),(260317,23,[1]),(268426207,1,[]),(8701447,6,[])]
        else
          if i < 46 then
            if i < 38 then
              if i < 34 then
                if i < 32 then
                  [(31,34,[1,5,7,11,13,23,33]),(6764983,12,[]),(1869605659,4,[3]),(46729562587,5,[]),(8256453769,5,[]),(40985821,1,[])]
                else
                  if i < 33 then [(77089,8,[]),(8701951,15,[9,11]),(110221,10,[5,7]),(388694540107,3,[]),(48106238101,1,[])] else [(357457,15,[9]),(120258035713,9,[3]),(2606889026089,4,[1]),(1759543,6,[]),(1515144967,1,[]),(157672275931,4,[])]
              else
                if i < 36 then
                  if i < 35 then [(32251777,12,[]),(46210934593,9,[]),(6073286143,11,[]),(14216753737,3,[]),(70923948817,6,[])] else [(178747,5,[]),(78919181083,9,[]),(37183,1,[]),(321817,6,[1])]
                else
                  if i < 37 then [(109722427,18,[]),(2820523,6,[]),(73224517,19,[13]),(72073,13,[7]),(32679903103,7,[7]),(162930418459,4,[]),(5173015963639,7,[]),(3571789021,1,[]),(729691423,1,[]),(446823961,1,[])] else [(37,39,[1]),(183769,19,[3,9]),(7995391,7,[1,5]),(1040179177,1,[])]
            else
              if i < 42 then
                if i < 40 then
                  if i < 39 then [(718651,18,[1,13]),(41308363,16,[]),(32505793,17,[]),(630582519241,7,[1]),(2064113347,2,[]),(17325313,10,[]),(12146480641,1,[]),(379510783,6,[]),(1685503,6,[])] else [(226441,24,[3,7,17]),(33673,4,[3]),(1741858213,2,[])]
                else
                  if i < 41 then [(10625282593,11,[]),(247777,2,[]),(7090903903,12,[])] else [(38273023,13,[]),(75671521,9,[1]),(73573663,8,[]),(10050130903,8,[7]),(1374517,2,[]),(11557215223,6,[]),(65367673519,1,[1]),(2791164217,2,[]),(47067547651,1,[])]
              else
                if i < 44 then
                  if i < 43 then [(2373247,23,[1]),(2011807,1,[]),(10379143,6,[])] else [(132571,28,[1,3,7,9,11,23]),(9510433,7,[]),(2421333289,13,[3]),(1099685761,2,[]),(5827682401,9,[])]
                else
                  if i < 45 then [(1470151,6,[]),(110233,6,[]),(1451898751,10,[9])] else [(444273559,4,[1]),(33060259,15,[11]),(15607,9,[5]),(10133361001,4,[]),(157928743,2,[]),(565645085623,6,[])]
          else
            if i < 54 then
              if i < 50 then
                if i < 48 then
                  if i < 47 then [(88147,14,[5]),(6823,10,[3,7]),(2288413,5,[]),(157671030733,1,[]),(1554749390977,1,[])] else [(15032385529,4,[]),(13607761,3,[3]),(81767280103,9,[3,7])]
                else
                  if i < 49 then [(37447,9,[5,9]),(16219417,2,[]),(154974228001,6,[]),(1231764727,6,[])] else [(131071,29,[5,9,19,23]),(28663,18,[11]),(11254387,5,[]),(13603,5,[]),(16252801,6,[]),(935322433,1,[])]
              else
                if i < 52 then
                  if i < 51 then [(90420541,4,[1]),(66573031,1,[]),(303792127,6,[])] else [(4084987903,14,[11]),(3355921,6,[3]),(24293339263,22,[]),(5868788693311,2,[])]
                else
                  if i < 53 then [(92671,23,[5,7]),(579109,4,[1,3]),(503809,4,[]),(16839391,6,[])] else [(1057,22,[1,13,17]),(55273,17,[7]),(1470913,16,[3,7]),(8910798241,3,[3]),(263101,6,[5])]
            else
              if i < 58 then
                if i < 56 then
                  if i < 55 then [(13934748229,11,[]),(9153271,6,[5]),(260046847,9,[])] else [(8126431,14,[1,3,5]),(191317,6,[]),(180581503,16,[]),(72343,7,[]),(1506469927,11,[]),(4898909623,2,[]),(10004413,1,[]),(315342061429,1,[])]
                else
                  if i < 57 then [(9343,26,[15]),(111942793,10,[]),(4849627,11,[]),(1060531,6,[]),(758643289,7,[1,3]),(33320557,7,[]),(179521,1,[1]),(66970621,6,[5]),(35642914951,5,[])] else [(3515563,8,[]),(91268677,11,[9]),(37076773,10,[]),(351868423,8,[]),(7598007647359,7,[1]),(239308475779,4,[1]),(48586200577,4,[]),(1134783181087,6,[]),(1413187,1,[])]
              else
                if i < 60 then
                  if i < 59 then [(56599303,14,[]),(64502791,12,[]),(3405877,2,[]),(166014721,6,[])] else [(520633,13,[7]),(6996433,14,[]),(66447289,9,[1,7,9]),(422743,4,[]),(1409173,3,[]),(1063,7,[]),(6926367649,2,[])]
                else
                  if i < 61 then [(1811527,11,[5]),(67099639,9,[1,3,5]),(8688172543,7,[]),(1349410889311,4,[])] else [(4194271,23,[3,15]),(61,23,[3,5,9,13,17,19]),(78822880441,7,[]),(9429127,9,[]),(2132515639,3,[])]
      else
        if i < 93 then
          if i < 77 then
            if i < 69 then
              if i < 65 then
                if i < 63 then
                  [(318242209,15,[1,3,7]),(11766542467,10,[]),(4831,11,[1,5]),(261470708281,7,[]),(1328316409,3,[1,3])]
                else
                  if i < 64 then [(9568183,8,[]),(1518321151,11,[]),(16643371,3,[1]),(478888853281,2,[]),(8321465311,7,[1,3])] else [(228223,31,[7]),(2624053711,5,[]),(109249,3,[3]),(34139537407,6,[5])]
              else
                if i < 67 then
                  if i < 66 then [(255311743,17,[7]),(531551299,9,[3]),(5587,8,[1]),(905587483,5,[]),(18538423,6,[]),(416151037,7,[]),(32438803,1,[])] else [(9459001,12,[1,3]),(718177,6,[5]),(2147477503,11,[]),(6981631,6,[]),(5287434793,1,[])]
                else
                  if i < 68 then [(4310147971,5,[]),(219943,13,[3]),(16097701,2,[]),(17240588671,7,[3]),(225007009,3,[])] else [(1444651903,14,[3]),(3036146017,14,[]),(1506459649,6,[]),(588593311,1,[]),(1073567479,2,[]),(111947323,6,[3]),(83969718529,4,[]),(4455398911,8,[5,7]),(435448171,1,[])]
            else
              if i < 73 then
                if i < 71 then
                  if i < 70 then [(3583,33,[3,11,19]),(18643,4,[3]),(6873130057,7,[]),(5732344896043,1,[]),(16539463,7,[7]),(866521,1,[1]),(510655051,1,[])] else [(2154403,8,[]),(43983553,10,[3,7]),(823,23,[11]),(22611907,1,[])]
                else
                  if i < 72 then [(13993321,5,[3,5]),(189791713,14,[7]),(6025857973,9,[]),(499561,14,[]),(617029,1,[]),(97172892067,2,[]),(21255792001,2,[]),(119319325369,4,[])] else [(56177882587,6,[]),(135361,8,[7]),(1410943,10,[]),(34120023169,14,[7]),(16139623,6,[]),(4755769,2,[]),(9623161,6,[3]),(19399,1,[]),(429557707,1,[])]
              else
                if i < 75 then
                  if i < 74 then [(73,35,[7,11,19]),(4331329,9,[1,7]),(22981633,1,[]),(332079097,9,[]),(15990781,9,[]),(60112646689,9,[5]),(75373,1,[])] else [(3640327,19,[]),(16891,2,[]),(54541,11,[5]),(47990521,1,[]),(332040193,2,[]),(66582091,1,[])]
                else
                  if i < 76 then [(23167,30,[5]),(1777657,9,[]),(1437301,13,[5]),(15637,19,[]),(2656632769,10,[3]),(4023103,1,[]),(5626246399,2,[]),(1261165038481,6,[])] else [(38346601,5,[]),(53539,5,[1]),(91930081,15,[3,7,9]),(42997,2,[]),(1256833,2,[]),(81816989929,5,[]),(2042828083,1,[])]
          else
            if i < 85 then
              if i < 81 then
                if i < 79 then
                  if i < 78 then [(14680063,12,[]),(1518270463,14,[3]),(38536609,6,[]),(8475153127,6,[5])] else [(11769217,10,[1,5]),(9623167,10,[])]
                else
                  if i < 80 then [(45223753,3,[])] else [(108763,12,[]),(4161409,4,[]),(22817737,3,[]),(79712911,3,[]),(2343239947,2,[]),(7478385193,2,[]),(263881,6,[])]
              else
                if i < 83 then
                  if i < 82 then [(2216689513,3,[]),(8113,3,[]),(151343041,9,[5]),(33777151,6,[]),(264429165733,3,[]),(1700857,1,[]),(65341,1,[1])] else []
                else
                  if i < 84 then [(4746493,8,[7]),(97168568353,3,[]),(6299108131,4,[1]),(81465325633,6,[])] else [(1186561,14,[13]),(23723851,14,[]),(28447,22,[1,9]),(19398619,6,[]),(5188003,8,[])]
            else
              if i < 89 then
                if i < 87 then
                  if i < 86 then [(265141,9,[3]),(262129,7,[1,3]),(94150687,11,[]),(213334021,2,[]),(89589331693,8,[]),(6219083634721,1,[])] else [(8305927,12,[]),(16530193,7,[]),(3036670123,7,[]),(14564863,12,[3,7]),(113197321,5,[3]),(1425013,2,[]),(64222201,9,[7]),(2354382847,10,[]),(78835982917,8,[1]),(8048401,3,[]),(8372191,6,[])]
                else
                  if i < 88 then [(4634551,14,[5,9]),(2533354633,7,[7]),(589,8,[7]),(1188823,5,[]),(138542047,4,[]),(157213,3,[]),(9239899,6,[3]),(169198370179,3,[]),(8129977,1,[])] else [(14565367,16,[]),(11408791,8,[]),(1444092193,4,[]),(2115864577,2,[]),(681553,2,[])]
              else
                if i < 91 then
                  if i < 90 then [(5611,26,[3]),(451523989,9,[9]),(10129,6,[3]),(1153183,12,[]),(261631,11,[1,5,11]),(32184313,2,[]),(5883529,8,[1]),(10033558927,4,[]),(263137,3,[]),(9225343,6,[])] else [(435073,7,[]),(73217041,3,[]),(195906343,1,[]),(8521654153,2,[])]
                else
                  if i < 92 then [(520092673,10,[3]),(28796001697,4,[]),(28442407,1,[1]),(110029,2,[1]),(2199001759777,4,[]),(19921459,2,[]),(31981507,1,[])] else [(16777183,22,[]),(917497,13,[1,5,13]),(266563849,7,[]),(7873,13,[3,11]),(4632799,18,[]),(1060567,9,[]),(12144607231,12,[]),(43734583,8,[]),(27060151,3,[1]),(90447691,1,[1]),(19370666311,6,[])]
        else
          if i < 109 then
            if i < 101 then
              if i < 97 then
                if i < 95 then
                  if i < 94 then [(220471,17,[1,5]),(1554942583,6,[]),(659054809,3,[3]),(1494350893309,1,[1])] else [(735439381,9,[7,9]),(881857,6,[]),(9586537,13,[9]),(2353,5,[]),(14062369,4,[]),(33339169,7,[3,5]),(9491659,9,[1]),(1399921,1,[]),(353251,3,[]),(333682451521801,8,[]),(24289023361,2,[]),(36783391,1,[1])]
                else
                  if i < 96 then [(20758297,3,[1]),(163911578773,1,[])] else [(19423,28,[3,15]),(28984321,12,[]),(1691083,16,[]),(19439136103,2,[]),(1052539,1,[]),(877782487,1,[1])]
              else
                if i < 99 then
                  if i < 98 then [(165232393,12,[]),(2155074049,10,[]),(21253062151,9,[3]),(64065337,3,[]),(20067081127,2,[1])] else [(917503,25,[7]),(94891903,12,[]),(69592609,10,[1]),(91929601,7,[1,5]),(1087681,9,[3]),(3497281,12,[]),(16539241,8,[5,7]),(2959639,4,[]),(2575162459,4,[1]),(1266669841,6,[]),(45093001,1,[1]),(2372664193,3,[]),(82397299441,6,[])]
                else
                  if i < 100 then [(2080358881,4,[]),(272729642881,2,[])] else [(4779391,18,[]),(4898413441,7,[]),(853,9,[3]),(20599279693,10,[]),(2823097,2,[]),(3470367013,1,[]),(44784208993,1,[])]
            else
              if i < 105 then
                if i < 103 then
                  if i < 102 then [(19177,18,[]),(189791743,13,[]),(29828260291,2,[])] else [(1046521,7,[1]),(341713,3,[]),(4242253,14,[]),(23534113,8,[]),(183470791681,4,[3])]
                else
                  if i < 104 then [(61849,10,[]),(4261379209,7,[1]),(103,13,[3,7,11]),(13657,6,[]),(6121993,3,[3]),(264429282721,3,[]),(5817324193,9,[]),(56157337,1,[1])] else [(455167,26,[]),(58261471,18,[7]),(77161,11,[1]),(4034929,3,[]),(2027431,5,[3]),(1087687,10,[1])]
              else
                if i < 107 then
                  if i < 106 then [(607,34,[1,5,21,25]),(79456894939,5,[3]),(898517857,2,[]),(5585911231,3,[1]),(1205374524547,4,[])] else [(2872801,10,[]),(125857,18,[17]),(8522760577,4,[]),(28594915321,7,[1]),(45635671,8,[])]
                else
                  if i < 108 then [(10297633,13,[]),(31231,11,[]),(4123,3,[3]),(82560031,6,[5]),(33291241,1,[])] else [(2903796769,3,[]),(315740287,13,[]),(1046527,9,[]),(593159041,7,[]),(4455390919,5,[1,5]),(2869,3,[1]),(27246409,1,[]),(638807407,1,[]),(29829890041,3,[]),(1745311,8,[1,7])]
          else
            if i < 117 then
              if i < 113 then
                if i < 111 then
                  if i < 110 then [(16252861,19,[]),(9621943,13,[]),(8444251,11,[3]),(939516703,9,[3]),(9876457,3,[])] else [(376614817,16,[]),(9397,16,[1,9]),(361,9,[3,5,9]),(34650409,13,[5]),(1048537,6,[]),(7891,3,[3]),(94709689,2,[]),(191150917,2,[]),(19173247,6,[]),(1080864091,3,[])]
                else
                  if i < 112 then [(54120229,11,[]),(21977671,13,[]),(79134889,15,[]),(1517286577,6,[])] else [(2574926533,5,[]),(129399397,7,[]),(39460759543,6,[])]
              else
                if i < 115 then
                  if i < 114 then [(277047889,7,[1]),(648697,8,[1,5]),(3709992961,7,[1]),(132241471,4,[]),(12146163703,9,[]),(2556780991,4,[]),(272961377641,3,[]),(266316133,5,[]),(15196015294717,13,[1,5]),(1033094527,7,[]),(220993,1,[])] else [(22561249,6,[]),(109971267403,1,[]),(532571275273,3,[]),(6803971,4,[]),(16909056852733,2,[]),(295829467,1,[])]
                else
                  if i < 116 then [] else [(11491147,13,[]),(76545829,9,[3]),(1678051,6,[]),(14152249,17,[11,15]),(129891361,5,[]),(54583,10,[]),(14110081,1,[]),(39191276911,1,[]),(12146156929,2,[])]
            else
              if i < 121 then
                if i < 119 then
                  if i < 118 then [(8590843,15,[]),(132894577,9,[]),(884641,3,[1,3])] else [(47439871,15,[3,13,15]),(6072286243,11,[3]),(469627393,2,[]),(67554007,7,[]),(94089727,6,[]),(3108995679337,2,[])]
                else
                  if i < 120 then [(594487,7,[1]),(134199277,15,[]),(1037585468767,1,[]),(1554757894177,1,[])] else [(19791721,9,[5,7]),(22459,9,[1,3]),(4432775329,8,[5,7]),(148963,14,[3,11]),(858995161,6,[1]),(24377441149,2,[])]
              else
                if i < 123 then
                  if i < 122 then [(39277,7,[1,5]),(230368012969,2,[]),(189659737,4,[]),(28983805951,10,[9]),(115196760859,1,[])] else [(74167,23,[13,21]),(10183750081,7,[7]),(556920679,2,[1]),(8255244793,4,[]),(33285860863,9,[3]),(907635244543,1,[])]
                else
                  if i < 124 then [(9661,20,[]),(523207,18,[1]),(4261412863,13,[]),(91258201,17,[7,11,17]),(92491,8,[]),(636484417,9,[]),(157839294433,1,[]),(754157233,1,[]),(388676998561,1,[]),(264429298303,7,[])] else [(29913416833,7,[7]),(66212167,3,[]),(2143059961,4,[])]
    else
      if i < 188 then
        if i < 156 then
          if i < 140 then
            if i < 132 then
              if i < 128 then
                if i < 126 then
                  [(79560097,17,[5]),(440881,9,[7]),(3036667903,7,[]),(431488201,4,[]),(17398441,2,[])]
                else
                  if i < 127 then [(40537,18,[13]),(94895947,6,[]),(730065001,11,[]),(137437511683,5,[3]),(66977719,4,[]),(1321814569,3,[]),(8170488121,3,[]),(2887,6,[5]),(3012929077,1,[])] else [(127,38,[25]),(90241153,3,[]),(3435934609,2,[]),(694261609,1,[1]),(218497,1,[1])]
              else
                if i < 130 then
                  if i < 129 then [(507901,27,[19]),(11286343,21,[3,7]),(1015423,14,[3]),(157645610539,3,[3]),(153976831,6,[]),(1149457,6,[])] else [(11861887,18,[9,13]),(4634593,11,[]),(759032161,16,[13]),(11173,13,[11]),(5110455007,8,[1]),(17732013601,6,[]),(46228864873,1,[]),(8156219527,2,[1]),(33763,1,[])]
                else
                  if i < 131 then [(11282329,13,[3]),(2545922497,10,[1,9]),(27898961119,5,[]),(37027,1,[]),(865917751,3,[]),(151144552411,4,[])] else [(850519,6,[]),(126133,4,[]),(939522247,11,[5]),(18918001,6,[]),(34807807,6,[5]),(38797201,1,[]),(626439557761,1,[]),(13183,6,[])]
            else
              if i < 136 then
                if i < 134 then
                  if i < 133 then [(1387,12,[5]),(75181,13,[5,7]),(129006853,12,[]),(18306817,4,[]),(40543,10,[]),(9195517,6,[]),(2866731121,6,[3]),(156749220769,1,[])] else [(3515137,19,[13]),(133,9,[3]),(1073911,14,[]),(632035201,4,[]),(217963513,3,[]),(106667101,1,[1]),(4350967,7,[1]),(66042273259,1,[])]
                else
                  if i < 135 then [(179170711,5,[1,5]),(4295497,14,[9]),(27493,9,[3]),(130022401,4,[]),(29228833,7,[]),(56885017,4,[]),(137437872127,9,[]),(529696729,1,[1]),(4065079,1,[])] else [(44311,7,[7]),(47068479457,4,[1]),(526231,11,[5,11]),(2366563,2,[]),(17182591,6,[])]
              else
                if i < 138 then
                  if i < 137 then [(889,28,[1,5,9,11,17]),(847261,4,[1]),(6913,6,[]),(4782439,4,[]),(2104771,5,[]),(39506281,4,[])] else [(32767,11,[]),(308295907,12,[])]
                else
                  if i < 139 then [(3670009,19,[]),(2130702241,14,[]),(151895047,15,[]),(116522119,7,[1,7]),(3758096383,8,[]),(134692009,2,[]),(588365473,1,[])] else [(64897,5,[1]),(13921603,5,[3]),(444409,4,[]),(734196223,6,[]),(11524487431,6,[]),(39845887,6,[])]
          else
            if i < 148 then
              if i < 144 then
                if i < 142 then
                  if i < 141 then [(741343,24,[7,11]),(253317121,13,[11,13]),(408517,9,[9]),(269383129,7,[]),(4745319043,5,[]),(45993631,6,[])] else [(130159,14,[1,7]),(65401,21,[3,9,13]),(620755771,15,[5,7]),(40734769057,4,[]),(376545823,13,[]),(157839086623,2,[])]
                else
                  if i < 143 then [(117440281,11,[3]),(1518338047,15,[]),(8797482121,3,[]),(55111,7,[1,5,7]),(68730217,4,[]),(2115864631,4,[]),(24103518847,6,[])] else [(46327,19,[13]),(3555307,16,[13]),(870636313,12,[]),(35461974409,14,[1,5]),(79004401,11,[]),(1440560929,9,[3,7]),(1147,3,[1]),(11767071907,3,[]),(16207,1,[1]),(111671047,6,[5])]
              else
                if i < 146 then
                  if i < 145 then [(2466721,16,[7,9]),(36037,16,[1,5]),(5148907,14,[5]),(75932723203,9,[]),(2454182011,2,[]),(9796817539,1,[])] else [(16252897,13,[1]),(20367540223,11,[]),(18489307,7,[]),(1651,6,[1]),(516026527,2,[1]),(8444287,12,[]),(8662657,7,[1,5])]
                else
                  if i < 147 then [(1048573,23,[11,23]),(22987,18,[9]),(536866807,16,[]),(3409,18,[3,11]),(33292033,24,[23]),(8071051,13,[7,9]),(33058603,4,[]),(9446534491,7,[]),(150678863593,1,[]),(7927,6,[]),(322681,1,[]),(33059653663,6,[])] else [(109081,13,[3]),(116522881,10,[]),(65407,10,[]),(8838261343,3,[]),(12051271681,2,[])]
            else
              if i < 152 then
                if i < 150 then
                  if i < 149 then [(3381871,9,[3,7,9]),(55117,7,[1]),(2636219263,6,[]),(14489372983,5,[])] else [(233044111,8,[]),(611742871,1,[]),(355063,8,[7]),(388693428043,3,[3]),(11398561,2,[]),(79004407,6,[]),(22642357,1,[])]
                else
                  if i < 151 then [(72187,9,[9]),(5840519401,3,[]),(108331,2,[1]),(2065853893,14,[3,7]),(2616108521011,3,[]),(186896795647,8,[])] else [(151,31,[5]),(2941767841,1,[]),(8910798841,3,[1])]
              else
                if i < 154 then
                  if i < 153 then [(7933,14,[3,7]),(735444961,7,[7]),(4921,4,[3]),(371686080439,3,[3])] else [(1321868059,4,[]),(39187073953,1,[]),(538766131,5,[]),(2491579,1,[]),(8322811,3,[3])]
                else
                  if i < 155 then [(16660279,8,[1]),(2413,12,[]),(934803721,12,[]),(8521164783583,14,[]),(11407351,1,[]),(10377247,6,[]),(33485311,7,[1,3]),(40735002751,6,[]),(6777907,1,[1]),(11466924361,3,[3]),(29679848311,7,[7])] else [(23538433,12,[]),(1159,6,[5]),(83007361,10,[1])]
        else
          if i < 172 then
            if i < 164 then
              if i < 160 then
                if i < 158 then
                  if i < 157 then [(94136773813,2,[]),(3382381,6,[3])] else [(2965471,23,[9]),(1979041,24,[23]),(1763683,15,[]),(17821457479,6,[]),(136364134561,4,[]),(2087473,10,[]),(12146611531,3,[]),(40453884511,1,[]),(24292290691,2,[]),(1663,6,[]),(179371,1,[]),(12437593317769,1,[])]
                else
                  if i < 159 then [(149503,39,[23]),(14039341,8,[]),(1087741,16,[5]),(1171620217,3,[]),(54985411291,3,[]),(777484957,6,[]),(1059406651,1,[])] else [(29212543,19,[]),(8419201,18,[]),(5166241,7,[7]),(364845727,2,[]),(47117377,7,[]),(577459,2,[])]
              else
                if i < 162 then
                  if i < 161 then [(20595463,13,[7]),(132239761,12,[3,9]),(9372733477,7,[]),(905588833,9,[3]),(469758457,8,[]),(115914689923,9,[]),(27429691,3,[1,3]),(6937,3,[1]),(32251903,6,[]),(2449454191,4,[1]),(77070463,6,[]),(361026763,1,[])] else [(13213,14,[]),(3036521857,5,[]),(111103,8,[]),(269233,2,[]),(2036614393729,1,[])]
                else
                  if i < 163 then [(4811581,13,[1,5]),(308641,18,[5,17]),(48975031,11,[5]),(1806014689,6,[]),(57968863,10,[])] else [(4681,21,[3,5]),(27271,8,[1,5]),(8169964321,8,[7]),(153970591,9,[3]),(188388835291,3,[]),(1567200991,8,[5]),(1032052927,3,[1]),(9876511,6,[]),(22575103,6,[])]
            else
              if i < 168 then
                if i < 166 then
                  if i < 165 then [(1766953,14,[]),(214267,3,[]),(2064113473,6,[]),(16981,6,[1])] else [(8419207,20,[]),(7146734209,8,[]),(1272971263,13,[]),(5287470283,7,[]),(137940153529,6,[]),(1287455971,3,[3])]
                else
                  if i < 167 then [(216479383,6,[]),(1440545641,9,[]),(131941,12,[1,9]),(88267,3,[]),(1478510303713,5,[]),(1470884011,3,[])] else [(56893,22,[]),(3428827,8,[]),(80829513601,4,[]),(19023457,6,[]),(9196807,9,[5]),(2568441981419527,6,[])]
              else
                if i < 170 then
                  if i < 169 then [(1820671,16,[3,5]),(188301121,10,[])] else [(1373641,2,[]),(2473021,1,[1]),(524257,6,[])]
                else
                  if i < 171 then [(741373,21,[]),(135961,12,[3,11]),(1800040897,5,[5]),(23558779,2,[]),(4745835631,2,[]),(11837581,1,[1])] else [(6697,18,[]),(4932594943,9,[3]),(872647,10,[]),(9492991,7,[]),(4134643,4,[]),(9709,2,[1]),(903047971,7,[5,7]),(73499497,4,[]),(452794633,1,[]),(20067117847,3,[1])]
          else
            if i < 180 then
              if i < 176 then
                if i < 174 then
                  if i < 173 then [(3937,19,[1,13]),(859152841,1,[]),(449972641,6,[]),(226168993,3,[]),(116916223,6,[]),(1755578257,2,[1])] else [(1410793,17,[3,7]),(66584449,16,[]),(19686103,3,[]),(315679319203,2,[]),(1131297448321,1,[])]
                else
                  if i < 175 then [(5091590143,13,[]),(519568417,6,[]),(11550861793,2,[]),(1280559253,1,[]),(66570754051,1,[]),(899809321,2,[]),(1459375669,2,[]),(612366631,6,[])] else [(1748641,7,[1,7]),(481034895361,6,[]),(38741562529,2,[]),(9211,7,[5]),(41198649721,7,[1]),(633334921,7,[1]),(261438842689,7,[]),(30064711903,10,[]),(4693,3,[]),(39331,1,[]),(63963007,8,[1,5])]
              else
                if i < 178 then
                  if i < 177 then [(3439,19,[9]),(29359897,16,[5]),(427,9,[1,9]),(182542687,6,[5])] else [(1994623,20,[7,11]),(2121127,21,[1]),(11767057,12,[1,5]),(8069827,3,[]),(115184008609,2,[]),(523261,6,[3]),(271505371,1,[]),(23881321,4,[])]
                else
                  if i < 179 then [(24605959,8,[]),(67876351,7,[5]),(2490349,2,[]),(294601,1,[]),(874411,1,[])] else [(18834857953,5,[]),(11940751,7,[]),(44857,2,[]),(1797035683,2,[]),(219553,2,[]),(27054967,6,[])]
            else
              if i < 184 then
                if i < 182 then
                  if i < 181 then [(79167337,10,[]),(109867,14,[]),(54118039,5,[1,3]),(2852293,2,[]),(2513548567,1,[])] else [(181,34,[3,5,7,9,11,17,23,31]),(4699,32,[1,3,15]),(226439329,1,[]),(11681049727,11,[5,9]),(4224511,6,[5])]
                else
                  if i < 183 then [(295609,4,[]),(38884793929,4,[]),(29359903,7,[]),(433,7,[3]),(20367379369,4,[])] else [(4816873,17,[]),(1834993,15,[]),(2227695463,9,[]),(82365797269,1,[])]
              else
                if i < 186 then
                  if i < 185 then [(216449281,6,[1,3,5]),(20366205193,5,[]),(1262961151,10,[3]),(13854592513,1,[]),(192984185731,2,[]),(6777937,2,[]),(4453742929,1,[])] else [(5636641,19,[1]),(1033114177,11,[5]),(116518903,10,[]),(440941,9,[3,9]),(1254194977,2,[]),(40424584807,1,[1])]
                else
                  if i < 187 then [(2147483647,26,[]),(306181783,5,[]),(2545792033,5,[]),(17225563,3,[3]),(265780321,9,[]),(556721449,4,[]),(6811573,7,[3,7]),(5189611,4,[]),(31561,4,[]),(1065315721,2,[1]),(72223,6,[])] else [(23548755931,7,[]),(4860673921,4,[]),(6073351807,9,[9])]
      else
        if i < 219 then
          if i < 203 then
            if i < 195 then
              if i < 191 then
                if i < 189 then
                  [(322723,12,[]),(65011447,18,[5,9]),(5700649,5,[3]),(154051,3,[1]),(289591,2,[]),(126943,6,[]),(3489841,6,[])]
                else
                  if i < 190 then [(255353533,9,[]),(56251297,4,[]),(2083489,2,[]),(223816387,2,[])] else [(253951,19,[1,5,7,17]),(16836517,21,[21]),(648523,6,[]),(379518967,17,[]),(574729,7,[1]),(460783780393,6,[]),(307509327703,6,[]),(1224734359,1,[]),(66977281,1,[])]
              else
                if i < 193 then
                  if i < 192 then [(47077249,12,[]),(13415137,2,[]),(8059801,7,[]),(591658897,4,[]),(2224167927493,4,[]),(4099432591,1,[]),(365016439,1,[])] else [(64503427,16,[1,13]),(1447,25,[]),(37591,13,[1,7,13]),(607576063,13,[3]),(4597759,8,[1,7]),(1433365561,7,[1]),(57968893,11,[7]),(128958721,2,[1]),(124939,2,[])]
                else
                  if i < 194 then [(57598458121,8,[]),(46879,4,[]),(9861071329,5,[]),(41306761,2,[1]),(515124481,1,[]),(870623311,1,[])] else [(1951,19,[3,7,11,17]),(55833889,19,[7,9]),(138531361,3,[]),(5883282817,4,[]),(1155547,3,[]),(70705635703,9,[3])]
            else
              if i < 199 then
                if i < 197 then
                  if i < 196 then [(636452863,12,[]),(149791,13,[7]),(28796002303,7,[]),(8227,2,[1]),(183859201,6,[1]),(139185217,6,[])] else [(1178641,15,[3,7]),(8658943,9,[7]),(252451,3,[1]),(45887263,16,[3]),(134688553,1,[])]
                else
                  if i < 198 then [(9458881,6,[]),(306151423,8,[]),(2067433,9,[3]),(3276751,6,[]),(1735163197,5,[1,5]),(529703569,2,[]),(651756139201,1,[]),(15272749530889,1,[])] else [(18019,12,[1]),(1241504179,11,[]),(176149,5,[]),(34288894087,2,[])]
              else
                if i < 201 then
                  if i < 200 then [(524287,27,[1,5]),(16646017,18,[1,9]),(3640201,11,[11]),(4024231,6,[1]),(73993,1,[]),(3709276696003,1,[]),(5598026593,1,[])] else [(27559,11,[1,3]),(1957,8,[]),(64699717,2,[1]),(340807,2,[1]),(9673237179493,1,[]),(2366631259,3,[1])]
                else
                  if i < 202 then [(703,7,[3,7]),(3491611,2,[]),(116916001,3,[])] else [(1202743,25,[3]),(11524290961,4,[]),(3967,11,[1,5,9]),(58701823,9,[7]),(17821563697,3,[])]
          else
            if i < 211 then
              if i < 207 then
                if i < 205 then
                  if i < 204 then [(40363,7,[]),(44881,5,[]),(349876633,8,[]),(2093041,6,[])] else [(23230224649,22,[]),(1691191,7,[1]),(269384197,16,[13]),(11769343,6,[]),(39109,1,[]),(37603,1,[])]
                else
                  if i < 206 then [(134239,15,[3,7]),(7019671,8,[1]),(543871,11,[1,3,11]),(9721142857,3,[]),(213334141,1,[]),(8522758417,6,[])] else [(23047,5,[1]),(528476241991,2,[]),(1963,5,[]),(28120489,1,[]),(179671,6,[]),(8675637174487,2,[]),(1191703,6,[])]
              else
                if i < 209 then
                  if i < 208 then [(9875551,9,[3]),(44383,26,[3,15,23]),(466091143,6,[]),(2405791,12,[1,9]),(10244473843,5,[]),(154321,8,[1]),(15769,2,[]),(255850531,1,[]),(2175373,10,[])] else [(1032056737,7,[1]),(19705607353,9,[]),(8491,7,[1,3]),(314209,3,[]),(874441,1,[1])]
                else
                  if i < 210 then [(1213,15,[]),(28321,15,[]),(65971,16,[1,7,9,15]),(44887,12,[]),(1052401,11,[3,7,9,11]),(158334523,5,[]),(327660127,8,[]),(48755627737,8,[]),(3471037,1,[1]),(5027096983,1,[]),(716334631,4,[]),(7371776584033,1,[])] else [(94150561,13,[1]),(24487519,7,[5])]
            else
              if i < 215 then
                if i < 213 then
                  if i < 212 then [(370687,25,[1,9,13,25]),(63463,25,[]),(105631,9,[]),(20366433379,2,[]),(5027239,3,[]),(66213007,3,[1]),(4231729189,5,[]),(44687289721,1,[]),(57189830641,6,[]),(6522697,1,[])] else [(33938173,13,[]),(14110177,2,[]),(19595507713,2,[]),(3774771934702729,5,[3]),(4336237,1,[])]
                else
                  if i < 214 then [(68718821377,9,[9]),(14914915687,4,[]),(556737289,16,[1,3,5,7]),(42883,1,[])] else [(66120391,6,[]),(888546991,5,[]),(7055071,9,[7,9])]
              else
                if i < 217 then
                  if i < 216 then [(602113,13,[7]),(16279,27,[9,21]),(1995163,3,[3]),(34120009507,6,[]),(16776553,1,[]),(660934921,1,[])] else [(4576699,9,[5]),(2820703,11,[3]),(31591,3,[3]),(108397,1,[])]
                else
                  if i < 218 then [(532672417,8,[]),(217,18,[1,9]),(7747,5,[1]),(2174881,7,[7]),(9253,3,[]),(47354881,2,[])] else [(18541,15,[7,9,13,15])]
        else
          if i < 235 then
            if i < 227 then
              if i < 223 then
                if i < 221 then
                  if i < 220 then [(133168771,11,[11]),(18793,16,[3]),(8251,16,[5,9,15]),(68182084489,6,[]),(432943,2,[]),(1755211,3,[])] else [(1082281,7,[]),(1744921,16,[1]),(38272951,5,[5]),(120224580361,4,[]),(1215159241,1,[]),(8321304577,4,[]),(192826786177,4,[]),(535764991,6,[]),(32024557,1,[])]
                else
                  if i < 222 then [(180070633,5,[]),(4237,6,[]),(499711,14,[7]),(13993471,13,[13]),(22565623,10,[3]),(1233108001,6,[1,3,5]),(1811514409,2,[])] else [(28984447,10,[1,9]),(409603,5,[]),(2594809,4,[3]),(429497617,2,[]),(31597,1,[]),(266286886903,6,[3])]
              else
                if i < 225 then
                  if i < 224 then [(223,33,[3,19]),(27331,22,[9,21]),(32505727,10,[]),(2580001,15,[3,5]),(1799948833,9,[3]),(7022294491,8,[3]),(54418027,2,[])] else [(189759487,13,[]),(589321,9,[1,9]),(539623,2,[]),(43609717,5,[]),(45130777,2,[]),(3527527,6,[]),(365074453,6,[])]
                else
                  if i < 226 then [(1297393,9,[3]),(10112563321,4,[]),(4160741383,7,[]),(554095777,7,[]),(353131,4,[3]),(40132828471,1,[]),(393135455941,6,[]),(262363444411,7,[7]),(7419985921,8,[])] else [(89833,15,[15]),(16660351,9,[]),(154591,6,[3]),(14399497993,1,[])]
            else
              if i < 231 then
                if i < 229 then
                  if i < 228 then [(8062849,14,[3,9]),(7074913,11,[3,7,11]),(5189401,7,[]),(156764809219,5,[]),(4977258809599,7,[]),(3436625461,1,[])] else [(134692099,13,[1,7]),(1007491,6,[]),(24073,2,[]),(4811647,8,[]),(7995331,5,[5]),(1399867639,1,[]),(536797111,6,[5])]
                else
                  if i < 230 then [(455041,26,[3,9,21]),(9152191,7,[3,5,7]),(3995647,6,[])] else [(11023,17,[7,11,15]),(289633,15,[]),(264031,11,[]),(877789147,2,[]),(6072126217,2,[]),(8521148022883,1,[]),(77287,1,[1]),(250477,1,[1])]
              else
                if i < 233 then
                  if i < 232 then [(1417879,12,[11]),(11682390619,7,[]),(871843711,2,[]),(118720072567,5,[]),(2115855433,1,[])] else [(574771,6,[]),(16969087,17,[1,9]),(2820217,5,[5]),(2029567,6,[5]),(8522760703,6,[]),(1493431,1,[])]
                else
                  if i < 234 then [(62983,21,[]),(4249,28,[7,11,13,15]),(5704459,11,[3,5,7]),(249727,12,[9]),(585735841,2,[1])] else [(37633,25,[]),(1224596353,4,[]),(367718497,3,[]),(31609,1,[]),(19593019321,8,[])]
          else
            if i < 243 then
              if i < 239 then
                if i < 237 then
                  if i < 236 then [(9271,21,[1,3,15]),(63487,22,[]),(13962361,16,[15]),(27060043,17,[]),(7634306129503,2,[]),(55973737,1,[])] else [(487,27,[5]),(33554167,19,[5]),(2199370417,5,[1])]
                else
                  if i < 238 then [(18986881,14,[3]),(34631209,14,[]),(15799,4,[]),(1188973,9,[]),(18811,2,[]),(599855243263,6,[])] else [(67108351,15,[3,15]),(2942209,20,[5]),(991,25,[3,11]),(11533,19,[]),(182537227,7,[1,5]),(33291121,5,[5]),(225762439,2,[1]),(65749,2,[1]),(150866047,6,[5])]
              else
                if i < 241 then
                  if i < 240 then [(44917,18,[1]),(2389759,2,[1]),(4302379,1,[])] else [(138542953,5,[]),(14328677353,3,[]),(9864961123,2,[]),(59659324039,1,[])]
                else
                  if i < 242 then [(1864368001,2,[1]),(2840557,2,[]),(2199002152993,5,[]),(192820348801,1,[]),(78553,6,[3]),(13045213,2,[])] else [(2080366303,10,[7]),(871854013,8,[]),(7200165409,6,[]),(460732521727,2,[]),(238572535681,1,[])]
            else
              if i < 247 then
                if i < 245 then
                  if i < 244 then [(18817,11,[1,5]),(33877,8,[]),(9796509661,8,[1]),(45198817,4,[]),(6219828937,2,[])] else [(66571993057,3,[]),(2006989,2,[]),(16259773,5,[]),(19864184671,6,[]),(2545937671,6,[]),(117440383,6,[]),(158025577,1,[])]
                else
                  if i < 246 then [(150343,26,[3]),(13424227,12,[9]),(1878523903,10,[]),(1046413,9,[]),(31369,1,[]),(602143,6,[])] else [(4513,8,[]),(224403031,7,[]),(3480361,1,[])]
              else
                if i < 249 then
                  if i < 248 then [(247,8,[]),(450756589,4,[])] else [(11041,14,[3]),(324289,11,[5,7]),(759163051,7,[]),(931923841,4,[]),(266286399487,11,[1,5]),(1113848641,6,[1,3])]
                else
                  if i < 250 then [(2257,17,[1,5]),(1291393,7,[7]),(155188027,6,[]),(7337983,11,[]),(2529479857,7,[]),(348877699,4,[]),(681463,1,[])] else [(79004257,11,[]),(22982563,11,[3]),(556924321,14,[1]),(699941611,4,[]),(593229463,2,[])]
  ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
    -- The bounded list is canonical in both directions and in ascending order.
    v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b * v.1-1))) = true := by
  intro Hit St Step buckets hint proper small screen rowsAt
  let ok (i : ℕ) : Bool := (rowsAt i).all (fun v =>
    v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1)))
  have block (lo n i : ℕ)
      (check : (List.range n).all (fun j => ok (lo+j)) = true)
      (hl : lo ≤ i) (hh : i < lo+n) : ok i = true := by
    have hm : i-lo ∈ List.range n := List.mem_range.mpr (by omega)
    have he : lo+(i-lo) = i := by omega
    simpa only [he] using (List.all_eq_true.mp check (i-lo) hm)
  intro i
  have hi := i.isLt
  change ok i.val = true
  by_cases h125 : i.val < 125
  ·
    by_cases h62 : i.val < 62
    ·
      by_cases h31 : i.val < 31
      ·
        by_cases h15 : i.val < 15
        ·
          by_cases h7 : i.val < 7
          ·
            exact block 0 7 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 7 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h23 : i.val < 23
          ·
            exact block 15 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 23 8 i.val (by decide +kernel) (by omega) (by omega)
      ·
        by_cases h46 : i.val < 46
        ·
          by_cases h38 : i.val < 38
          ·
            exact block 31 7 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 38 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h54 : i.val < 54
          ·
            exact block 46 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 54 8 i.val (by decide +kernel) (by omega) (by omega)
    ·
      by_cases h93 : i.val < 93
      ·
        by_cases h77 : i.val < 77
        ·
          by_cases h69 : i.val < 69
          ·
            exact block 62 7 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 69 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h85 : i.val < 85
          ·
            exact block 77 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 85 8 i.val (by decide +kernel) (by omega) (by omega)
      ·
        by_cases h109 : i.val < 109
        ·
          by_cases h101 : i.val < 101
          ·
            exact block 93 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 101 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h117 : i.val < 117
          ·
            exact block 109 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 117 8 i.val (by decide +kernel) (by omega) (by omega)
  ·
    by_cases h188 : i.val < 188
    ·
      by_cases h156 : i.val < 156
      ·
        by_cases h140 : i.val < 140
        ·
          by_cases h132 : i.val < 132
          ·
            exact block 125 7 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 132 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h148 : i.val < 148
          ·
            exact block 140 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 148 8 i.val (by decide +kernel) (by omega) (by omega)
      ·
        by_cases h172 : i.val < 172
        ·
          by_cases h164 : i.val < 164
          ·
            exact block 156 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 164 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h180 : i.val < 180
          ·
            exact block 172 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 180 8 i.val (by decide +kernel) (by omega) (by omega)
    ·
      by_cases h219 : i.val < 219
      ·
        by_cases h203 : i.val < 203
        ·
          by_cases h195 : i.val < 195
          ·
            exact block 188 7 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 195 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h211 : i.val < 211
          ·
            exact block 203 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 211 8 i.val (by decide +kernel) (by omega) (by omega)
      ·
        by_cases h235 : i.val < 235
        ·
          by_cases h227 : i.val < 227
          ·
            exact block 219 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 227 8 i.val (by decide +kernel) (by omega) (by omega)
        ·
          by_cases h243 : i.val < 243
          ·
            exact block 235 8 i.val (by decide +kernel) (by omega) (by omega)
          ·
            exact block 243 8 i.val (by decide +kernel) (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_debit_prod :
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod),
    L.prod = t * (debit L t).prod := by
  intro debit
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
  exact @debit_prod

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_mem_of_mem_debit :
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t),
    p ∈ L := by
  intro debit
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
  exact @mem_of_mem_debit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_rounded_upper :
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  ∀ {k d : ℕ} (hd : 0 < d),
    (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
  intro scale rounded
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
  exact @rounded_upper

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_below_spec :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let scale : ℕ := 2^96
  let below (s : St) (m : ℕ) : Bool :=
    decide (2^s.2.2*(2^64+1)*scale < 2^65*den s*(scale-m))
  ∀ {s : St} {m : ℕ} (h : below s m = true),
    m < scale ∧
      (2:ℚ)^s.2.2 * ((2:ℚ)^64+1) / ((den s : ℚ) * (2:ℚ)^64) <
        2 * (1 - (m:ℚ)/(scale:ℚ)) := by
  intro St den scale below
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
      norm_num at hcast ⊢ <;> exact hcast
    refine ⟨hm, ?_⟩
    have aux : (2:ℚ)^s.2.2*((2:ℚ)^64+1) / ((den s:ℚ)*(2:ℚ)^64) <
        (2*((scale:ℚ)-(m:ℚ)))/(scale:ℚ) := by
      apply (div_lt_div_iff₀ (mul_pos hdq (by positivity)) hsq).mpr
      exact hq.trans_eq (by ring)
    have eq : (2*((scale:ℚ)-(m:ℚ)))/(scale:ℚ) = 2*(1-(m:ℚ)/(scale:ℚ)) := by
      field_simp [hsq.ne'] <;> ring
    exact aux.trans_eq eq
  exact @below_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_top :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
    v.foldl (lowerStep L p) a ≤ a := by
  intro Hit label lowerStep
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  exact @lowerWalk_top

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_le_cap :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
    lower N L v p ≤ 64*N+1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @proof_lowerWalk_top
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  exact @lower_le_cap

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
    v.foldl (lowerStep L p) a ≤ r.1 := by
  intro Hit label lowerStep
  have lowerWalk_top :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ),
        v.foldl (lowerStep L p) a ≤ a := @proof_lowerWalk_top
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
  exact @lowerWalk_hit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_le_hit :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1),
    lower N L v (label L r.2.1) ≤ r.1 := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_hit :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p),
        v.foldl (lowerStep L p) a ≤ r.1 := @proof_lowerWalk_hit
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 :=
    lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  exact @lower_le_hit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lowerWalk_floor :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1),
    b ≤ v.foldl (lowerStep L p) a := by
  intro Hit label lowerStep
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
  exact @lowerWalk_floor

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_lower_range :
  let Hit := ℕ × ℕ × ℕ
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1),
    N ≤ lower N L v p := by
  intro Hit label lower
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ :=
    if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  have lowerWalk_floor :
      ∀ (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
          (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1),
        b ≤ v.foldl (lowerStep L p) a := @proof_lowerWalk_floor
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p :=
    lowerWalk_floor L p v _ _ (by omega) hv
  exact @lower_range

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_prime_mem_of_dvd_list :
  ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
    p ∈ L := by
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
  exact @prime_mem_of_dvd_list

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_find_donor :
  ∀ (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t),
    ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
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
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  exact @find_donor

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_label_dvd_mem :
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p),
    label L t ∈ L ∧ label L t ∣ t := by
  intro label
  have prime_mem_of_dvd_list :
      ∀ {p : ℕ} (hp : p.Prime) {L : List ℕ}
          (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod),
        p ∈ L := @proof_prime_mem_of_dvd_list
  have find_donor :
      ∀ (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t),
        ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := @proof_find_donor
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  exact @label_dvd_mem

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_pick_sources :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  ∀ {x : Option Hit} {h r : Hit}
      (he : pick x h = some r),
    r = h ∨ x = some r := by
  intro Hit pick
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  exact @pick_sources

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_foldPick_sources :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  ∀ {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r),
    r ∈ v ∨ x = some r := by
  intro Hit pick
  have pick_sources :
      ∀ {x : Option Hit} {h r : Hit}
          (he : pick x h = some r),
        r = h ∨ x = some r := @proof_pick_sources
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
  exact @foldPick_sources

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_pick_keep :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b),
    AtMost (pick x h) b := by
  intro Hit pick AtMost
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  exact @pick_keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_pick_new :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {x : Option Hit} (h : Hit),
    AtMost (pick x h) h.1 := by
  intro Hit pick AtMost
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  exact @pick_new

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_foldPick_keep :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b),
    AtMost (v.foldl pick x) b := by
  intro Hit pick AtMost
  have pick_keep :
      ∀ {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b),
        AtMost (pick x h) b := @proof_pick_keep
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  exact @foldPick_keep

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_foldPick_new :
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
    AtMost (v.foldl pick x) h.1 := by
  intro Hit pick AtMost
  have pick_new :
      ∀ {x : Option Hit} (h : Hit),
        AtMost (pick x h) h.1 := @proof_pick_new
  have foldPick_keep :
      ∀ (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b),
        AtMost (v.foldl pick x) b := @proof_foldPick_keep
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  exact @foldPick_new

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_firstHit_mem :
  let Hit := ℕ × ℕ × ℕ
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
    r ∈ v := by
  intro Hit firstHit
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  have foldPick_sources :
      ∀ {v : List Hit} {x : Option Hit} {r : Hit}
          (he : v.foldl pick x = some r),
        r ∈ v ∨ x = some r := @proof_foldPick_sources
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  exact @firstHit_mem

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_firstHit_min :
  let Hit := ℕ × ℕ × ℕ
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  ∀ {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v),
    r.1 ≤ h.1 := by
  intro Hit firstHit
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  have foldPick_new :
      ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
        AtMost (v.foldl pick x) h.1 := @proof_foldPick_new
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  exact @firstHit_min

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_firstHit_none :
  let Hit := ℕ × ℕ × ℕ
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  ∀ {v : List Hit} (h : firstHit v = none),
    ∀ r, r ∉ v := by
  intro Hit firstHit
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b
  have foldPick_new :
      ∀ {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v),
        AtMost (v.foldl pick x) h.1 := @proof_foldPick_new
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  exact @firstHit_none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_accZero (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  ∀ (s : St),
    accepted 0 s = false := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero (s : St) : accepted 0 s = false := rfl
  exact @accZero

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_accSucc (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  ∀ (k : ℕ) (s : St),
    accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  exact @accSucc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_accepted_sound (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  ∀ (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w),
    ∀ fuel s, accepted fuel s = true → ¬P s := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted
  have accZero :
      ∀ (s : St),
        accepted 0 s = false := @proof_accZero hint rowsAt
  have accSucc :
      ∀ (k : ℕ) (s : St),
        accepted (k+1) s =
          (match step s with
           | .inl _ => true
           | .inr (.inl v) => accepted k v
           | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := @proof_accSucc hint rowsAt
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
  exact @accepted_sound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_divisor_sublist :
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  ∀ {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod),
    ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
  intro subProducts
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
  exact @divisor_sublist

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_exponent_in_row :
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N),
    ∃ j ∈ List.range 7, start N t + j = b := by
  intro start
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
  exact @exponent_in_row

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_proper_prime :
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  ∀ {q : ℕ} (hq : Nat.Prime q) (d : ℕ),
    proper q d = false := by
  intro proper
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  exact @proper_prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_screen_prime (hint : ℕ → ℕ) :
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
    screen q = true := by
  intro proper small screen Eligible
  have proper_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (d : ℕ),
        proper q d = false := @proof_proper_prime
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : small.any (proper q) = false := by
      apply List.any_eq_false.mpr
      intro d _ h
      exact (by decide : false ≠ true) ((proper_prime hq d).symm.trans h)
    have hc : decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧
        q ≠ 8191 ∧ q ≠ 16381) = true := decide_eq_true he
    change (decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧
      q ≠ 8191 ∧ q ≠ 16381) && !(small.any (proper q)) &&
      !(proper q (hint q))) = true
    rw [hc,hany,show proper q (hint q) = false from proper_prime hq _]
    rfl
  exact @screen_prime

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_raw_mem_row_of_form (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true),
    (⟨q,t,b⟩ : Hit) ∈ rawRow N t := by
  intro Hit proper small screen start rawRow
  have exponent_in_row :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N),
        ∃ j ∈ List.range 7, start N t + j = b := @proof_exponent_in_row
  have raw_mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ rawRow N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [rawRow, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  exact @raw_mem_row_of_form

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_foundIn :
  ∀ {T : Type} (f : T → Bool) (xs : List T) {v : T}
      (hf : xs.find? f = some v),
    v ∈ xs := by
  have foundIn {T : Type} (f : T → Bool) (xs : List T) {v : T}
      (hf : xs.find? f = some v) : v ∈ xs := by
    induction xs with
    | nil => simp [List.find?] at hf
    | cons a xs ih =>
      by_cases ha : f a = true
      · have he : a = v := Option.some.inj (by simpa [List.find?,ha] using hf)
        exact List.mem_cons.mpr (Or.inl he.symm)
      · have hfalse : f a = false := by cases hv : f a <;> simp_all
        apply List.mem_cons_of_mem
        exact ih (by simpa [List.find?,hfalse] using hf)
  exact @foundIn

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_mem_row_of_form (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q+1 = 2^b*t) (hlo : N ≤ q) (hhi : q ≤ 64*N)
      (hs : screen q = true),
    ((q,t,b) : Hit) ∈ row N t := by
  intro Hit proper small screen start rawRow row
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have raw_mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
          (hs : screen q = true),
        (⟨q,t,b⟩ : Hit) ∈ rawRow N t := @proof_raw_mem_row_of_form hint
  have foundIn :
      ∀ {T : Type} (f : T → Bool) (xs : List T) {v : T}
          (hf : xs.find? f = some v),
        v ∈ xs := @proof_foundIn
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q+1 = 2^b*t) (hlo : N ≤ q) (hhi : q ≤ 64*N)
      (hs : screen q = true) : ((q,t,b) : Hit) ∈ row N t := by
    have hraw := raw_mem_row_of_form ht hb heq hlo hhi hs
    have hpow : 2 ≤ 2^b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    cases hf : (rowsAt (t%251)).find? (fun v => v.1 == t) with
    | none => simpa only [row,if_neg hguard,hf] using hraw
    | some v =>
      by_cases ok : v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t
      · have emax : b ≤ v.2.1 := by
          by_contra! he
          have pp : 2^(v.2.1+1) ≤ 2^b :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have pm := Nat.mul_le_mul_right t pp
          have htmax := ok.2
          omega
        have hrow := foundIn _ _ hf
        have hall := List.all_eq_true.mp (catalogueChecked ⟨t%251,Nat.mod_lt _ (by decide)⟩) v hrow
        have heqs : v.2.2 = ((List.range v.2.1).map (·+1)).filter
            (fun j => screen (2^j*v.1-1)) := by simpa using hall
        have hbin : b ∈ v.2.2 := by
          rw [heqs]
          apply List.mem_filter.mpr
          refine ⟨List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
          simpa only [ok.1,hq] using hs
        simp only [row,if_neg hguard,hf,if_pos ok]
        apply List.mem_filterMap.mpr
        exact ⟨b,hbin,by simp [hq,hb,hlo,hhi]⟩
      · simpa only [row,if_neg hguard,hf,if_neg ok] using hraw
  exact @mem_row_of_form

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_root_mem_hits (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N),
    (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
  intro Hit proper small screen subProducts start rawRow row hits oddPart Capacity Eligible
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have divisor_sublist :
      ∀ {L : List ℕ} {d : ℕ}
          (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod),
        ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := @proof_divisor_sublist
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @proof_screen_prime hint
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q+1 = 2^b*t) (hlo : N ≤ q) (hhi : q ≤ 64*N)
          (hs : screen q = true),
        ((q,t,b) : Hit) ∈ row N t := @proof_mem_row_of_form hint rowsAt catalogueChecked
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
  exact @root_mem_hits

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_subProduct_closed :
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
    P t := by
  intro subProducts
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
  exact @subProduct_closed

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_raw_row_spec (hint : ℕ → ℕ) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ rawRow N t),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
  intro Hit proper small screen start rawRow
  have raw_row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ rawRow N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [rawRow] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  exact @raw_row_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_row_spec (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
  intro Hit proper small screen start rawRow row
  have raw_row_spec :
      ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ rawRow N t),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := @proof_raw_row_spec hint
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    by_cases hg : 64*N+1 < 2*t
    · simp [row,hg] at hr
    · cases hf : (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => exact raw_row_spec ht (by simpa only [row,if_neg hg,hf] using hr)
      | some v =>
        by_cases ok : v.1=t ∧ 64*N+1 < 2^(v.2.1+1)*t
        · simp only [row,if_neg hg,hf,if_pos ok] at hr
          obtain ⟨b,_,he⟩ := List.mem_filterMap.mp hr
          try dsimp only at he
          split at he
          next win =>
            have eqh := Option.some.inj he
            subst h
            have pos := Nat.mul_pos (Nat.two_pow_pos b) ht
            exact ⟨win.2.1,win.2.2,rfl,win.1,by dsimp only; omega⟩
          next _ => simp at he
        · exact raw_row_spec ht (by simpa only [row,if_neg hg,hf,if_neg ok] using hr)
  exact @row_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_hits_spec (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
    N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
  intro Hit proper small screen subProducts start rawRow row hits
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @proof_subProduct_closed
  have row_spec :
      ∀ {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := @proof_row_spec hint rowsAt
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  exact @hits_spec

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_hits_canonical (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  ∀ {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L),
    h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
  intro Hit proper small screen subProducts start rawRow row hits oddPart
  have subProduct_closed :
      ∀ {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
          (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
          (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L),
        P t := @proof_subProduct_closed
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint rowsAt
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
  exact @hits_canonical

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_residual_le :
  ∀ (R : Finset ℕ),
    (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := by
  have residual_le (R : Finset ℕ) :
      (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := by
    exact Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  exact @residual_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_state_strict :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R),
    2^s.2.2*(∏ p ∈ R, (p+1)) < 2*den s*(∏ p ∈ R, p) := by
  intro St den StateBalance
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
  exact @state_strict

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_not_above :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R),
    2^s.2.2 < 2*den s := by
  intro St den StateBalance
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := @proof_residual_le
  have state_strict :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R),
        2^s.2.2*(∏ p ∈ R, (p+1)) < 2*den s*(∏ p ∈ R, p) := @proof_state_strict
  have not_above {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) : 2^s.2.2 < 2*den s := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) (state_strict (s:=s) E)
  exact @not_above

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_state_cutoff_le :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R, s.1 ≤ p),
    ∀ p ∈ R, cutoff s ≤ p := by
  intro St den cutoff StateBalance
  have residual_le :
      ∀ (R : Finset ℕ),
        (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := @proof_residual_le
  have state_strict :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R),
        2^s.2.2*(∏ p ∈ R, (p+1)) < 2*den s*(∏ p ∈ R, p) := @proof_state_strict
  have not_above :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R),
        2^s.2.2 < 2*den s := @proof_not_above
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
  exact @state_cutoff_le

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_upper_nonneg :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let upper (s : St) : ℚ :=
    (1+1/(2:ℚ)^64)*(2:ℚ)^s.2.2/(den s:ℚ)
  ∀ (s : St),
    0 ≤ upper s := by
  intro St den upper
  have upper_nonneg (s : St) : 0 ≤ upper s := by
    dsimp only [upper]
    positivity
  exact @upper_nonneg

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_upper_eq_quotient :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let upper (s : St) : ℚ :=
    (1+1/(2:ℚ)^64)*(2:ℚ)^s.2.2/(den s:ℚ)
  ∀ (s : St),
    upper s = (2:ℚ)^s.2.2*((2:ℚ)^64+1)/((den s:ℚ)*(2:ℚ)^64) := by
  intro St den upper
  have upper_eq_quotient (s : St) :
      upper s = (2:ℚ)^s.2.2*((2:ℚ)^64+1)/((den s:ℚ)*(2:ℚ)^64) := by
    dsimp only [upper]
    by_cases hd : (den s:ℚ) = 0
    · simp [hd]
    · field_simp [hd] <;> ring
  exact @upper_eq_quotient

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_state_index :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
      (hD : 0 < s.2.1.prod),
    ((1+1/(2:ℚ)^a)*(2:ℚ)^s.2.2/(den s:ℚ)) *
        (∏ p ∈ R, (1+1/(p:ℚ))) = 2 := by
  intro St den StateBalance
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
  exact @state_index

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_state_upper :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let upper (s : St) : ℚ :=
    (1+1/(2:ℚ)^64)*(2:ℚ)^s.2.2/(den s:ℚ)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ}
      (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
      (hD : 0 < s.2.1.prod) (ha : 64 ≤ a),
    (2:ℚ) ≤ upper s * ∏ p ∈ R, (1+1/(p:ℚ)) := by
  intro St den StateBalance upper
  have state_index :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
          (hD : 0 < s.2.1.prod),
        ((1+1/(2:ℚ)^a)*(2:ℚ)^s.2.2/(den s:ℚ)) *
            (∏ p ∈ R, (1+1/(p:ℚ))) = 2 := @proof_state_index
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
  exact @state_upper

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
    0 < L.prod := by
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  exact @ledger_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_count :
  ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
    L.prod.factorization p = L.count p := by
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @proof_ledger_pos
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
  exact @ledger_count

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_ledger_sum :
  ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D),
    (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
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
  exact @ledger_sum

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_covered_sum :
  ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v),
    ∑ q ∈ Q, w q ≤ (v.map w).sum := by
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @proof_ledger_sum
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  exact @covered_sum

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_atom_bound :
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
    mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
  intro scale rounded mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @proof_rounded_upper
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
  exact @atom_bound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_pure_cost (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ)) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
    ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
  intro Hit proper small screen start rawRow row scale rounded tailPower mersenneCost mass
  have rounded_upper :
      ∀ {k d : ℕ} (hd : 0 < d),
        (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := @proof_rounded_upper
  have covered_sum :
      ∀ (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
          (inc : ∀ q ∈ Q, q ∈ v),
        ∑ q ∈ Q, w q ≤ (v.map w).sum := @proof_covered_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @proof_atom_bound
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
  exact @pure_cost

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_node_mass (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ :=
    v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ :=
    ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ :=
    mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q),
    (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
  intro Hit proper small screen subProducts start rawRow row hits label lower scale rounded tailPower mersenneCost totalCost oddPart roots mass Capacity Eligible
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have lower_le_cap :
      ∀ (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ),
        lower N L v p ≤ 64*N+1 := @proof_lower_le_cap
  have lower_le_hit :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
          (hr : r ∈ v) (e : r.2.1 ≠ 1),
        lower N L v (label L r.2.1) ≤ r.1 := @proof_lower_le_hit
  have lower_range :
      ∀ {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
          (hv : ∀ r ∈ v, N ≤ r.1),
        N ≤ lower N L v p := @proof_lower_range
  have label_dvd_mem :
      ∀ {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
          (hp : ∀ p ∈ L, Nat.Prime p),
        label L t ∈ L ∧ label L t ∣ t := @proof_label_dvd_mem
  have screen_prime :
      ∀ {q : ℕ} (hq : Nat.Prime q) (he : Eligible q),
        screen q = true := @proof_screen_prime hint
  have mem_row_of_form :
      ∀ {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
          (heq : q+1 = 2^b*t) (hlo : N ≤ q) (hhi : q ≤ 64*N)
          (hs : screen q = true),
        ((q,t,b) : Hit) ∈ row N t := @proof_mem_row_of_form hint rowsAt catalogueChecked
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N),
        (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @proof_root_mem_hits hint rowsAt catalogueChecked
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint rowsAt
  have ledger_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p),
        0 < L.prod := @proof_ledger_pos
  have ledger_count :
      ∀ {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a),
        L.prod.factorization p = L.count p := @proof_ledger_count
  have ledger_sum :
      ∀ (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
          (inc : ∀ p ∈ L, p ∈ D),
        (∑ p ∈ D, L.count p * w p) = (L.map w).sum := @proof_ledger_sum
  have atom_bound :
      ∀ {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q),
        mass q ≤ (rounded 2 (m-1) : ℚ) / scale := @proof_atom_bound
  have pure_cost :
      ∀ {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
          (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
          (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)),
        ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := @proof_pure_cost hint rowsAt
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
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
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
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  exact @node_mass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_list_prod_pos :
  ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p),
    0 < L.prod := by
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  exact @list_prod_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_donor_pos :
  let St := ℕ × List ℕ × ℕ
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
    0 < s.2.1.prod := by
  intro St oddPart Capacity StateBalance Eligible Model
  have list_prod_pos :
      ∀ {L : List ℕ} (hp : ∀ p ∈ L, 0 < p),
        0 < L.prod := @proof_list_prod_pos
  have donor_pos {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R) :
      0 < s.2.1.prod :=
    list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  exact @donor_pos

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_cutoff_six :
  let St := ℕ × List ℕ × ℕ
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
    6 ≤ cutoff s := by
  intro St den cutoff oddPart Capacity StateBalance Eligible Model
  have cutoff_six {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R) :
      6 ≤ cutoff s :=
    M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  exact @cutoff_six

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_covered (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
    (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
  intro Hit St proper small screen subProducts start rawRow row hits den cutoff oddPart roots Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have root_mem_hits :
      ∀ {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
          (hcap : Capacity R L.prod)
          (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
          (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
          (hlo : N ≤ q) (hhi : q ≤ 64*N),
        (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := @proof_root_mem_hits hint rowsAt catalogueChecked
  have state_cutoff_le :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R, s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @proof_state_cutoff_le
  have covered {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  exact @covered

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_first_le_residual (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    ∀ p ∈ R, v.1 ≤ p := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit den cutoff oddPart Capacity StateBalance Eligible Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @proof_firstHit_mem
  have firstHit_min :
      ∀ {v : List Hit} {r : Hit} (hr : firstHit v = some r)
          {h : Hit} (hh : h ∈ v),
        r.1 ≤ h.1 := @proof_firstHit_min
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint rowsAt
  have covered :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @proof_covered hint rowsAt catalogueChecked
  have first_le_residual {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  exact @first_le_residual

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_empty_window (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit den cutoff oddPart Capacity StateBalance Eligible Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have firstHit_none :
      ∀ {v : List Hit} (h : firstHit v = none),
        ∀ r, r ∉ v := @proof_firstHit_none
  have covered :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s),
        (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := @proof_covered hint rowsAt catalogueChecked
  have empty_window {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  exact @empty_window

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_skip_model :
  let St := ℕ × List ℕ × ℕ
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a k : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
    Model a (skip s k) R := by
  intro St skip oddPart Capacity StateBalance Eligible Model
  have skip_model {a k : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1) : Model a (skip s k) R :=
    ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  exact @skip_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_jump_model (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none),
    Model a (skip s (64*cutoff s)) R := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit den cutoff skip oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have cutoff_six :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
        6 ≤ cutoff s := @proof_cutoff_six
  have empty_window :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        ∀ p ∈ R, 64*cutoff s+1 ≤ p := @proof_empty_window hint rowsAt catalogueChecked
  have skip_model :
      ∀ {a k : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
        Model a (skip s k) R := @proof_skip_model
  have jump_model {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model a (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  exact @jump_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_first_is_root (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    ∀ r ∈ R, ¬r ∣ v.1+1 := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit den cutoff oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have first_le_residual :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @proof_first_le_residual hint rowsAt catalogueChecked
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
  exact @first_is_root

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_present_model (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R),
    Model a (take s v) (R.erase v.1) := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit debit den cutoff take oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have debit_prod :
      ∀ (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
          (ht : t ∣ L.prod),
        L.prod = t * (debit L t).prod := @proof_debit_prod
  have mem_of_mem_debit :
      ∀ {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t),
        p ∈ L := @proof_mem_of_mem_debit
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @proof_firstHit_mem
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint rowsAt
  have hits_canonical :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L),
        h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := @proof_hits_canonical hint rowsAt
  have cutoff_six :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
        6 ≤ cutoff s := @proof_cutoff_six
  have first_le_residual :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @proof_first_le_residual hint rowsAt catalogueChecked
  have first_is_root :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        ∀ r ∈ R, ¬r ∣ v.1+1 := @proof_first_is_root hint rowsAt catalogueChecked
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
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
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
  exact @present_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_fork_model (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let firstHit (v : List Hit) : Option Hit :=
    v.foldl (fun (x : Option Hit) h => match x with
      | none => some h
      | some prev => if h.1 < prev.1 then some h else x) none
  let debit (L : List ℕ) : ℕ → List ℕ :=
    L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := 5*s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((2^s.2.2)/(2*den s-2^s.2.2)+1)
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit} (M : Model a s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v),
    Model a (skip s v.1) R ∨ Model a (take s v) (R.erase v.1) := by
  intro Hit St proper small screen subProducts start rawRow row hits firstHit debit den cutoff skip take oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have firstHit_mem :
      ∀ {v : List Hit} {r : Hit} (h : firstHit v = some r),
        r ∈ v := @proof_firstHit_mem
  have hits_spec :
      ∀ {N : ℕ} {L : List ℕ} {h : Hit}
          (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L),
        N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
            h.1+1 = 2^h.2.2*h.2.1 := @proof_hits_spec hint rowsAt
  have cutoff_six :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
        6 ≤ cutoff s := @proof_cutoff_six
  have first_le_residual :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        ∀ p ∈ R, v.1 ≤ p := @proof_first_le_residual hint rowsAt catalogueChecked
  have skip_model :
      ∀ {a k : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 6 ≤ k+1),
        Model a (skip s k) R := @proof_skip_model
  have present_model :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit}
          (M : Model a s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
          (hq : v.1 ∈ R),
        Model a (take s v) (R.erase v.1) := @proof_present_model hint rowsAt catalogueChecked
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
  exact @fork_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_step_model (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => Model a v R
      | .inr (.inr (h,v,w)) => Model a v R ∨ Model a w (R.erase h.1) := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have not_above :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R),
        2^s.2.2 < 2*den s := @proof_not_above
  have jump_model :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = none),
        Model a (skip s (64*cutoff s)) R := @proof_jump_model hint rowsAt catalogueChecked
  have fork_model :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} {v : Hit} (M : Model a s R)
          (hf : firstHit (hits (cutoff s) s.2.1) = some v),
        Model a (skip s v.1) R ∨ Model a (take s v) (R.erase v.1) := @proof_fork_model hint rowsAt catalogueChecked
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
  exact @step_model

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_move (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} (ha : 64 ≤ a) (s : St)
      (hs : ∃ R : Finset ℕ, Model a s R),
    match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model a v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model a v R) ∨ (∃ R : Finset ℕ, Model a w R) := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step oddPart Capacity StateBalance Eligible Model
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let upper (s : St) : ℚ :=
    (1+1/(2:ℚ)^64)*(2:ℚ)^s.2.2/(den s:ℚ)
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have below_spec :
      ∀ {s : St} {m : ℕ} (h : below s m = true),
        m < scale ∧
          (2:ℚ)^s.2.2 * ((2:ℚ)^64+1) / ((den s : ℚ) * (2:ℚ)^64) <
            2 * (1 - (m:ℚ)/(scale:ℚ)) := @proof_below_spec
  have state_cutoff_le :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R, s.1 ≤ p),
        ∀ p ∈ R, cutoff s ≤ p := @proof_state_cutoff_le
  have upper_nonneg :
      ∀ (s : St),
        0 ≤ upper s := @proof_upper_nonneg
  have upper_eq_quotient :
      ∀ (s : St),
        upper s = (2:ℚ)^s.2.2*((2:ℚ)^64+1)/((den s:ℚ)*(2:ℚ)^64) := @proof_upper_eq_quotient
  have state_upper :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ}
          (E : StateBalance a s.2.2 s.2.1.prod R) (hR : ∀ p ∈ R, 0 < p)
          (hD : 0 < s.2.1.prod) (ha : 64 ≤ a),
        (2:ℚ) ≤ upper s * ∏ p ∈ R, (1+1/(p:ℚ)) := @proof_state_upper
  have node_mass :
      ∀ {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
          (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
          (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
          (hfloor : ∀ q ∈ R, N ≤ q),
        (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := @proof_node_mass hint rowsAt catalogueChecked
  have donor_pos :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R),
        0 < s.2.1.prod := @proof_donor_pos
  have step_model :
      ∀ {a : ℕ} {s : St} {R : Finset ℕ} (M : Model a s R)
          (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => Model a v R
          | .inr (.inr (h,v,w)) => Model a v R ∨ Model a w (R.erase h.1) := @proof_step_model hint rowsAt catalogueChecked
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
  exact @move

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_accepted_impossible (hint : ℕ → ℕ) (rowsAt : ℕ → List (ℕ × ℕ × List ℕ))
    (catalogueEvidence :
      let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
      let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
      let screen (q : ℕ) : Bool :=
        decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
          !(small.any (proper q)) && !(proper q (hint q))
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true) :
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
  let screen (q : ℕ) : Bool :=
    decide (7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381) &&
      !(small.any (proper q)) && !(proper q (hint q))
  let subProducts (L : List ℕ) : List ℕ :=
    L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a fuel : ℕ} {s : St} {R : Finset ℕ}
      (ha : 64 ≤ a) (checked : accepted fuel s = true) (M : Model a s R),
    False := by
  intro Hit St Step proper small screen subProducts start rawRow row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted oddPart Capacity StateBalance Eligible Model
  have catalogueChecked :
      ∀ i : Fin 251, (rowsAt i.val).all (fun v =>
          v.2.2 == ((List.range v.2.1).map (·+1)).filter (fun b => screen (2^b*v.1-1))) = true := catalogueEvidence
  have accepted_sound :
      ∀ (P : St → Prop)
          (move : ∀ s, P s → match step s with
            | .inl _ => False
            | .inr (.inl v) => P v
            | .inr (.inr (_,v,w)) => P v ∨ P w),
        ∀ fuel s, accepted fuel s = true → ¬P s := @proof_accepted_sound hint rowsAt
  have move :
      ∀ {a : ℕ} (ha : 64 ≤ a) (s : St)
          (hs : ∃ R : Finset ℕ, Model a s R),
        match step s with
          | .inl _ => False
          | .inr (.inl v) => ∃ R : Finset ℕ, Model a v R
          | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model a v R) ∨ (∃ R : Finset ℕ, Model a w R) := @proof_move hint rowsAt catalogueChecked
  have accepted_impossible {a fuel : ℕ} {s : St} {R : Finset ℕ}
      (ha : 64 ≤ a) (checked : accepted fuel s = true) (M : Model a s R) : False :=
    accepted_sound (fun s => ∃ R : Finset ℕ, Model a s R) (move ha)
      fuel s checked ⟨R,M⟩
  exact @accepted_impossible

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem proof_initial_model :
  let St := ℕ × List ℕ × ℕ
  let initial : St := (6,[19,19,181],19)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let initialKnown : Finset ℕ := {3,5,8191,16381}
  let core : ℕ := 19^2*181^2
  let coreSum : ℕ := (1+19^2)*(1+181^2)
  let Balance (a : ℕ) (S : Finset ℕ) : Prop :=
    (2^a+1)*coreSum*(∏ p ∈ S,(p+1)) = 2^(a+1)*core*(∏ p ∈ S,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ {a : ℕ} {S : Finset ℕ}
      (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
      (hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ)) (E : Balance a S)
      (ha : a%4=2),
    Model a initial (S \ initialKnown) := by
  intro St initial oddPart Capacity StateBalance initialKnown core coreSum Balance Eligible Model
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
  exact @initial_model


end Core19181Packed

/-! The confirmed transitions exclude models throughout each covered subtree. -/
namespace Core19181Packed

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem tree_rules :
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
  let rawRow (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let rowsAt (i : ℕ) : List (ℕ × ℕ × List ℕ) :=
    if i < 125 then
      if i < 62 then
        if i < 31 then
          if i < 15 then
            if i < 7 then
              if i < 3 then
                if i < 1 then
                  []
                else
                  if i < 2 then [(1,57,[3,5,7,17,19,31]),(76693051,7,[]),(1328171521,3,[3]),(11838667,1,[])] else [(260045791,11,[5,9,11]),(33672907,2,[]),(27487845079,7,[1]),(9876601,4,[]),(55689121,4,[]),(337434869281,1,[]),(23995351,1,[]),(17048999874541,1,[1]),(11377845125011,1,[1])]
              else
                if i < 5 then
                  if i < 4 then [(45965131,5,[]),(1709804579941,4,[]),(54975690157,9,[1])] else [(2263,14,[]),(94154371,8,[1,3,7]),(18829,9,[1,9]),(8287,13,[1]),(438889819,5,[3]),(252259,3,[])]
                else
                  if i < 6 then [(588587977,4,[]),(21804877,4,[]),(14399687779,7,[1]),(11399923,1,[]),(554171359,1,[1]),(74803,1,[]),(1108813087,6,[])] else [(287401,7,[1]),(5110458649,7,[1]),(7074943,13,[]),(1052449,6,[3]),(2391283,2,[]),(47068201471,7,[]),(10220910013,9,[3]),(188276863,9,[7])]
            else
              if i < 11 then
                if i < 9 then
                  if i < 8 then [(7,38,[1,5,9,17,21,29]),(16573,22,[]),(5313259873,13,[]),(188308741,13,[3,7]),(536851357,3,[]),(37657,11,[]),(1009027,1,[])] else [(259,13,[5,7,9]),(712597,5,[]),(32505763,8,[]),(146454241,5,[]),(16642871017,3,[]),(7457468287,7,[]),(5091844993,8,[3]),(302668609,1,[]),(1032053023,1,[])]
                else
                  if i < 10 then [(511,18,[1,7,9,11,15]),(2748961,5,[]),(898517761,6,[]),(28799375557,8,[])] else [(67353601,5,[]),(113770027,3,[]),(68718952447,6,[]),(7164657211,1,[]),(180524983,6,[]),(646631948161,2,[])]
              else
                if i < 13 then
                  if i < 12 then [(1210736161,10,[]),(1769059,6,[]),(574801,13,[1]),(10220917297,7,[5]),(142572781561,4,[1])] else [(1267,14,[5]),(32893,6,[]),(10330921,8,[5]),(57598343233,1,[]),(962064285703,6,[])]
                else
                  if i < 14 then [(4063201,17,[1]),(23724031,12,[1,9]),(22574953,3,[]),(13,13,[3,7]),(54229,2,[1]),(150613,1,[])] else [(155383,39,[15,35]),(1433977,15,[5,9]),(857179,10,[]),(2747209,9,[3]),(8701933,6,[])]
          else
            if i < 23 then
              if i < 19 then
                if i < 17 then
                  if i < 16 then [(11491297,4,[1]),(27430801,8,[5])] else [(5749171,22,[]),(9961453,9,[7])]
                else
                  if i < 18 then [(2299177,15,[5,13]),(65779,10,[3]),(274921321,6,[1]),(18848611,5,[]),(2527,1,[]),(1021,6,[3]),(294691,3,[3]),(4252410391,6,[])] else [(5791,33,[3,13,15,21]),(11342959,14,[7]),(13958881,9,[3]),(7340011,8,[]),(160909,7,[1]),(3758067649,6,[]),(63831577,4,[]),(233044231,3,[3]),(373793591263,7,[7])]
              else
                if i < 21 then
                  if i < 20 then [(19,28,[1,3,5,21]),(233699593,14,[7]),(90290743,13,[]),(636483811,10,[]),(8123383,9,[]),(33151,6,[1,3]),(325878151849,1,[]),(699946651,1,[1])] else [(1777,7,[]),(129787,4,[]),(1714099,1,[])]
                else
                  if i < 22 then [(19733641,21,[]),(15583,31,[7,31]),(1073733343,14,[]),(1149601,18,[3,11]),(2483008987,9,[]),(348895543,2,[]),(182115079,8,[]),(2830297,9,[5]),(66641023,12,[11]),(321055247677441,9,[3]),(55684873,1,[])] else [(1227091081,3,[1]),(1470889891,3,[1]),(116523007,10,[]),(170024497207,8,[1]),(148305631,6,[])]
            else
              if i < 27 then
                if i < 25 then
                  if i < 24 then [(162169,20,[19]),(73801051,15,[13]),(277083943,3,[]),(33285611521,2,[]),(323773421473,2,[])] else [(28124323,17,[]),(576571,25,[13,15]),(39728133691,6,[]),(730144717,15,[5]),(156766306231,4,[1]),(7244710663,13,[7,11]),(233044237,6,[])]
                else
                  if i < 26 then [(47448061,13,[7,11]),(81465286921,5,[]),(9816728497,4,[1]),(446655529,4,[]),(8126401,16,[1]),(139231231,6,[]),(31651,1,[]),(150679352671,1,[]),(2042479393,1,[])] else [(1783,31,[7]),(13715419,11,[9]),(24103551361,4,[]),(28442593,1,[]),(3631927099836289,5,[]),(80264246149,2,[]),(14399590663,6,[])]
              else
                if i < 29 then
                  if i < 28 then [(735457,7,[1]),(131551,12,[1,7]),(255327769,2,[]),(16926615241,5,[]),(1440555793,3,[3]),(9864800521,3,[1,3]),(42178934089,1,[])] else [(15841,8,[5]),(39460947709,5,[1,5]),(272730423169,3,[]),(36613147,2,[]),(1032928531,1,[]),(10183226401,6,[5]),(154393,1,[])]
                else
                  if i < 30 then [(4860608503,14,[]),(69505384411,4,[]),(23269429921,7,[5]),(44707,1,[1]),(738800172511,2,[])] else [(3498217,15,[1]),(260317,23,[1]),(268426207,1,[]),(8701447,6,[])]
        else
          if i < 46 then
            if i < 38 then
              if i < 34 then
                if i < 32 then
                  [(31,34,[1,5,7,11,13,23,33]),(6764983,12,[]),(1869605659,4,[3]),(46729562587,5,[]),(8256453769,5,[]),(40985821,1,[])]
                else
                  if i < 33 then [(77089,8,[]),(8701951,15,[9,11]),(110221,10,[5,7]),(388694540107,3,[]),(48106238101,1,[])] else [(357457,15,[9]),(120258035713,9,[3]),(2606889026089,4,[1]),(1759543,6,[]),(1515144967,1,[]),(157672275931,4,[])]
              else
                if i < 36 then
                  if i < 35 then [(32251777,12,[]),(46210934593,9,[]),(6073286143,11,[]),(14216753737,3,[]),(70923948817,6,[])] else [(178747,5,[]),(78919181083,9,[]),(37183,1,[]),(321817,6,[1])]
                else
                  if i < 37 then [(109722427,18,[]),(2820523,6,[]),(73224517,19,[13]),(72073,13,[7]),(32679903103,7,[7]),(162930418459,4,[]),(5173015963639,7,[]),(3571789021,1,[]),(729691423,1,[]),(446823961,1,[])] else [(37,39,[1]),(183769,19,[3,9]),(7995391,7,[1,5]),(1040179177,1,[])]
            else
              if i < 42 then
                if i < 40 then
                  if i < 39 then [(718651,18,[1,13]),(41308363,16,[]),(32505793,17,[]),(630582519241,7,[1]),(2064113347,2,[]),(17325313,10,[]),(12146480641,1,[]),(379510783,6,[]),(1685503,6,[])] else [(226441,24,[3,7,17]),(33673,4,[3]),(1741858213,2,[])]
                else
                  if i < 41 then [(10625282593,11,[]),(247777,2,[]),(7090903903,12,[])] else [(38273023,13,[]),(75671521,9,[1]),(73573663,8,[]),(10050130903,8,[7]),(1374517,2,[]),(11557215223,6,[]),(65367673519,1,[1]),(2791164217,2,[]),(47067547651,1,[])]
              else
                if i < 44 then
                  if i < 43 then [(2373247,23,[1]),(2011807,1,[]),(10379143,6,[])] else [(132571,28,[1,3,7,9,11,23]),(9510433,7,[]),(2421333289,13,[3]),(1099685761,2,[]),(5827682401,9,[])]
                else
                  if i < 45 then [(1470151,6,[]),(110233,6,[]),(1451898751,10,[9])] else [(444273559,4,[1]),(33060259,15,[11]),(15607,9,[5]),(10133361001,4,[]),(157928743,2,[]),(565645085623,6,[])]
          else
            if i < 54 then
              if i < 50 then
                if i < 48 then
                  if i < 47 then [(88147,14,[5]),(6823,10,[3,7]),(2288413,5,[]),(157671030733,1,[]),(1554749390977,1,[])] else [(15032385529,4,[]),(13607761,3,[3]),(81767280103,9,[3,7])]
                else
                  if i < 49 then [(37447,9,[5,9]),(16219417,2,[]),(154974228001,6,[]),(1231764727,6,[])] else [(131071,29,[5,9,19,23]),(28663,18,[11]),(11254387,5,[]),(13603,5,[]),(16252801,6,[]),(935322433,1,[])]
              else
                if i < 52 then
                  if i < 51 then [(90420541,4,[1]),(66573031,1,[]),(303792127,6,[])] else [(4084987903,14,[11]),(3355921,6,[3]),(24293339263,22,[]),(5868788693311,2,[])]
                else
                  if i < 53 then [(92671,23,[5,7]),(579109,4,[1,3]),(503809,4,[]),(16839391,6,[])] else [(1057,22,[1,13,17]),(55273,17,[7]),(1470913,16,[3,7]),(8910798241,3,[3]),(263101,6,[5])]
            else
              if i < 58 then
                if i < 56 then
                  if i < 55 then [(13934748229,11,[]),(9153271,6,[5]),(260046847,9,[])] else [(8126431,14,[1,3,5]),(191317,6,[]),(180581503,16,[]),(72343,7,[]),(1506469927,11,[]),(4898909623,2,[]),(10004413,1,[]),(315342061429,1,[])]
                else
                  if i < 57 then [(9343,26,[15]),(111942793,10,[]),(4849627,11,[]),(1060531,6,[]),(758643289,7,[1,3]),(33320557,7,[]),(179521,1,[1]),(66970621,6,[5]),(35642914951,5,[])] else [(3515563,8,[]),(91268677,11,[9]),(37076773,10,[]),(351868423,8,[]),(7598007647359,7,[1]),(239308475779,4,[1]),(48586200577,4,[]),(1134783181087,6,[]),(1413187,1,[])]
              else
                if i < 60 then
                  if i < 59 then [(56599303,14,[]),(64502791,12,[]),(3405877,2,[]),(166014721,6,[])] else [(520633,13,[7]),(6996433,14,[]),(66447289,9,[1,7,9]),(422743,4,[]),(1409173,3,[]),(1063,7,[]),(6926367649,2,[])]
                else
                  if i < 61 then [(1811527,11,[5]),(67099639,9,[1,3,5]),(8688172543,7,[]),(1349410889311,4,[])] else [(4194271,23,[3,15]),(61,23,[3,5,9,13,17,19]),(78822880441,7,[]),(9429127,9,[]),(2132515639,3,[])]
      else
        if i < 93 then
          if i < 77 then
            if i < 69 then
              if i < 65 then
                if i < 63 then
                  [(318242209,15,[1,3,7]),(11766542467,10,[]),(4831,11,[1,5]),(261470708281,7,[]),(1328316409,3,[1,3])]
                else
                  if i < 64 then [(9568183,8,[]),(1518321151,11,[]),(16643371,3,[1]),(478888853281,2,[]),(8321465311,7,[1,3])] else [(228223,31,[7]),(2624053711,5,[]),(109249,3,[3]),(34139537407,6,[5])]
              else
                if i < 67 then
                  if i < 66 then [(255311743,17,[7]),(531551299,9,[3]),(5587,8,[1]),(905587483,5,[]),(18538423,6,[]),(416151037,7,[]),(32438803,1,[])] else [(9459001,12,[1,3]),(718177,6,[5]),(2147477503,11,[]),(6981631,6,[]),(5287434793,1,[])]
                else
                  if i < 68 then [(4310147971,5,[]),(219943,13,[3]),(16097701,2,[]),(17240588671,7,[3]),(225007009,3,[])] else [(1444651903,14,[3]),(3036146017,14,[]),(1506459649,6,[]),(588593311,1,[]),(1073567479,2,[]),(111947323,6,[3]),(83969718529,4,[]),(4455398911,8,[5,7]),(435448171,1,[])]
            else
              if i < 73 then
                if i < 71 then
                  if i < 70 then [(3583,33,[3,11,19]),(18643,4,[3]),(6873130057,7,[]),(5732344896043,1,[]),(16539463,7,[7]),(866521,1,[1]),(510655051,1,[])] else [(2154403,8,[]),(43983553,10,[3,7]),(823,23,[11]),(22611907,1,[])]
                else
                  if i < 72 then [(13993321,5,[3,5]),(189791713,14,[7]),(6025857973,9,[]),(499561,14,[]),(617029,1,[]),(97172892067,2,[]),(21255792001,2,[]),(119319325369,4,[])] else [(56177882587,6,[]),(135361,8,[7]),(1410943,10,[]),(34120023169,14,[7]),(16139623,6,[]),(4755769,2,[]),(9623161,6,[3]),(19399,1,[]),(429557707,1,[])]
              else
                if i < 75 then
                  if i < 74 then [(73,35,[7,11,19]),(4331329,9,[1,7]),(22981633,1,[]),(332079097,9,[]),(15990781,9,[]),(60112646689,9,[5]),(75373,1,[])] else [(3640327,19,[]),(16891,2,[]),(54541,11,[5]),(47990521,1,[]),(332040193,2,[]),(66582091,1,[])]
                else
                  if i < 76 then [(23167,30,[5]),(1777657,9,[]),(1437301,13,[5]),(15637,19,[]),(2656632769,10,[3]),(4023103,1,[]),(5626246399,2,[]),(1261165038481,6,[])] else [(38346601,5,[]),(53539,5,[1]),(91930081,15,[3,7,9]),(42997,2,[]),(1256833,2,[]),(81816989929,5,[]),(2042828083,1,[])]
          else
            if i < 85 then
              if i < 81 then
                if i < 79 then
                  if i < 78 then [(14680063,12,[]),(1518270463,14,[3]),(38536609,6,[]),(8475153127,6,[5])] else [(11769217,10,[1,5]),(9623167,10,[])]
                else
                  if i < 80 then [(45223753,3,[])] else [(108763,12,[]),(4161409,4,[]),(22817737,3,[]),(79712911,3,[]),(2343239947,2,[]),(7478385193,2,[]),(263881,6,[])]
              else
                if i < 83 then
                  if i < 82 then [(2216689513,3,[]),(8113,3,[]),(151343041,9,[5]),(33777151,6,[]),(264429165733,3,[]),(1700857,1,[]),(65341,1,[1])] else []
                else
                  if i < 84 then [(4746493,8,[7]),(97168568353,3,[]),(6299108131,4,[1]),(81465325633,6,[])] else [(1186561,14,[13]),(23723851,14,[]),(28447,22,[1,9]),(19398619,6,[]),(5188003,8,[])]
            else
              if i < 89 then
                if i < 87 then
                  if i < 86 then [(265141,9,[3]),(262129,7,[1,3]),(94150687,11,[]),(213334021,2,[]),(89589331693,8,[]),(6219083634721,1,[])] else [(8305927,12,[]),(16530193,7,[]),(3036670123,7,[]),(14564863,12,[3,7]),(113197321,5,[3]),(1425013,2,[]),(64222201,9,[7]),(2354382847,10,[]),(78835982917,8,[1]),(8048401,3,[]),(8372191,6,[])]
                else
                  if i < 88 then [(4634551,14,[5,9]),(2533354633,7,[7]),(589,8,[7]),(1188823,5,[]),(138542047,4,[]),(157213,3,[]),(9239899,6,[3]),(169198370179,3,[]),(8129977,1,[])] else [(14565367,16,[]),(11408791,8,[]),(1444092193,4,[]),(2115864577,2,[]),(681553,2,[])]
              else
                if i < 91 then
                  if i < 90 then [(5611,26,[3]),(451523989,9,[9]),(10129,6,[3]),(1153183,12,[]),(261631,11,[1,5,11]),(32184313,2,[]),(5883529,8,[1]),(10033558927,4,[]),(263137,3,[]),(9225343,6,[])] else [(435073,7,[]),(73217041,3,[]),(195906343,1,[]),(8521654153,2,[])]
                else
                  if i < 92 then [(520092673,10,[3]),(28796001697,4,[]),(28442407,1,[1]),(110029,2,[1]),(2199001759777,4,[]),(19921459,2,[]),(31981507,1,[])] else [(16777183,22,[]),(917497,13,[1,5,13]),(266563849,7,[]),(7873,13,[3,11]),(4632799,18,[]),(1060567,9,[]),(12144607231,12,[]),(43734583,8,[]),(27060151,3,[1]),(90447691,1,[1]),(19370666311,6,[])]
        else
          if i < 109 then
            if i < 101 then
              if i < 97 then
                if i < 95 then
                  if i < 94 then [(220471,17,[1,5]),(1554942583,6,[]),(659054809,3,[3]),(1494350893309,1,[1])] else [(735439381,9,[7,9]),(881857,6,[]),(9586537,13,[9]),(2353,5,[]),(14062369,4,[]),(33339169,7,[3,5]),(9491659,9,[1]),(1399921,1,[]),(353251,3,[]),(333682451521801,8,[]),(24289023361,2,[]),(36783391,1,[1])]
                else
                  if i < 96 then [(20758297,3,[1]),(163911578773,1,[])] else [(19423,28,[3,15]),(28984321,12,[]),(1691083,16,[]),(19439136103,2,[]),(1052539,1,[]),(877782487,1,[1])]
              else
                if i < 99 then
                  if i < 98 then [(165232393,12,[]),(2155074049,10,[]),(21253062151,9,[3]),(64065337,3,[]),(20067081127,2,[1])] else [(917503,25,[7]),(94891903,12,[]),(69592609,10,[1]),(91929601,7,[1,5]),(1087681,9,[3]),(3497281,12,[]),(16539241,8,[5,7]),(2959639,4,[]),(2575162459,4,[1]),(1266669841,6,[]),(45093001,1,[1]),(2372664193,3,[]),(82397299441,6,[])]
                else
                  if i < 100 then [(2080358881,4,[]),(272729642881,2,[])] else [(4779391,18,[]),(4898413441,7,[]),(853,9,[3]),(20599279693,10,[]),(2823097,2,[]),(3470367013,1,[]),(44784208993,1,[])]
            else
              if i < 105 then
                if i < 103 then
                  if i < 102 then [(19177,18,[]),(189791743,13,[]),(29828260291,2,[])] else [(1046521,7,[1]),(341713,3,[]),(4242253,14,[]),(23534113,8,[]),(183470791681,4,[3])]
                else
                  if i < 104 then [(61849,10,[]),(4261379209,7,[1]),(103,13,[3,7,11]),(13657,6,[]),(6121993,3,[3]),(264429282721,3,[]),(5817324193,9,[]),(56157337,1,[1])] else [(455167,26,[]),(58261471,18,[7]),(77161,11,[1]),(4034929,3,[]),(2027431,5,[3]),(1087687,10,[1])]
              else
                if i < 107 then
                  if i < 106 then [(607,34,[1,5,21,25]),(79456894939,5,[3]),(898517857,2,[]),(5585911231,3,[1]),(1205374524547,4,[])] else [(2872801,10,[]),(125857,18,[17]),(8522760577,4,[]),(28594915321,7,[1]),(45635671,8,[])]
                else
                  if i < 108 then [(10297633,13,[]),(31231,11,[]),(4123,3,[3]),(82560031,6,[5]),(33291241,1,[])] else [(2903796769,3,[]),(315740287,13,[]),(1046527,9,[]),(593159041,7,[]),(4455390919,5,[1,5]),(2869,3,[1]),(27246409,1,[]),(638807407,1,[]),(29829890041,3,[]),(1745311,8,[1,7])]
          else
            if i < 117 then
              if i < 113 then
                if i < 111 then
                  if i < 110 then [(16252861,19,[]),(9621943,13,[]),(8444251,11,[3]),(939516703,9,[3]),(9876457,3,[])] else [(376614817,16,[]),(9397,16,[1,9]),(361,9,[3,5,9]),(34650409,13,[5]),(1048537,6,[]),(7891,3,[3]),(94709689,2,[]),(191150917,2,[]),(19173247,6,[]),(1080864091,3,[])]
                else
                  if i < 112 then [(54120229,11,[]),(21977671,13,[]),(79134889,15,[]),(1517286577,6,[])] else [(2574926533,5,[]),(129399397,7,[]),(39460759543,6,[])]
              else
                if i < 115 then
                  if i < 114 then [(277047889,7,[1]),(648697,8,[1,5]),(3709992961,7,[1]),(132241471,4,[]),(12146163703,9,[]),(2556780991,4,[]),(272961377641,3,[]),(266316133,5,[]),(15196015294717,13,[1,5]),(1033094527,7,[]),(220993,1,[])] else [(22561249,6,[]),(109971267403,1,[]),(532571275273,3,[]),(6803971,4,[]),(16909056852733,2,[]),(295829467,1,[])]
                else
                  if i < 116 then [] else [(11491147,13,[]),(76545829,9,[3]),(1678051,6,[]),(14152249,17,[11,15]),(129891361,5,[]),(54583,10,[]),(14110081,1,[]),(39191276911,1,[]),(12146156929,2,[])]
            else
              if i < 121 then
                if i < 119 then
                  if i < 118 then [(8590843,15,[]),(132894577,9,[]),(884641,3,[1,3])] else [(47439871,15,[3,13,15]),(6072286243,11,[3]),(469627393,2,[]),(67554007,7,[]),(94089727,6,[]),(3108995679337,2,[])]
                else
                  if i < 120 then [(594487,7,[1]),(134199277,15,[]),(1037585468767,1,[]),(1554757894177,1,[])] else [(19791721,9,[5,7]),(22459,9,[1,3]),(4432775329,8,[5,7]),(148963,14,[3,11]),(858995161,6,[1]),(24377441149,2,[])]
              else
                if i < 123 then
                  if i < 122 then [(39277,7,[1,5]),(230368012969,2,[]),(189659737,4,[]),(28983805951,10,[9]),(115196760859,1,[])] else [(74167,23,[13,21]),(10183750081,7,[7]),(556920679,2,[1]),(8255244793,4,[]),(33285860863,9,[3]),(907635244543,1,[])]
                else
                  if i < 124 then [(9661,20,[]),(523207,18,[1]),(4261412863,13,[]),(91258201,17,[7,11,17]),(92491,8,[]),(636484417,9,[]),(157839294433,1,[]),(754157233,1,[]),(388676998561,1,[]),(264429298303,7,[])] else [(29913416833,7,[7]),(66212167,3,[]),(2143059961,4,[])]
    else
      if i < 188 then
        if i < 156 then
          if i < 140 then
            if i < 132 then
              if i < 128 then
                if i < 126 then
                  [(79560097,17,[5]),(440881,9,[7]),(3036667903,7,[]),(431488201,4,[]),(17398441,2,[])]
                else
                  if i < 127 then [(40537,18,[13]),(94895947,6,[]),(730065001,11,[]),(137437511683,5,[3]),(66977719,4,[]),(1321814569,3,[]),(8170488121,3,[]),(2887,6,[5]),(3012929077,1,[])] else [(127,38,[25]),(90241153,3,[]),(3435934609,2,[]),(694261609,1,[1]),(218497,1,[1])]
              else
                if i < 130 then
                  if i < 129 then [(507901,27,[19]),(11286343,21,[3,7]),(1015423,14,[3]),(157645610539,3,[3]),(153976831,6,[]),(1149457,6,[])] else [(11861887,18,[9,13]),(4634593,11,[]),(759032161,16,[13]),(11173,13,[11]),(5110455007,8,[1]),(17732013601,6,[]),(46228864873,1,[]),(8156219527,2,[1]),(33763,1,[])]
                else
                  if i < 131 then [(11282329,13,[3]),(2545922497,10,[1,9]),(27898961119,5,[]),(37027,1,[]),(865917751,3,[]),(151144552411,4,[])] else [(850519,6,[]),(126133,4,[]),(939522247,11,[5]),(18918001,6,[]),(34807807,6,[5]),(38797201,1,[]),(626439557761,1,[]),(13183,6,[])]
            else
              if i < 136 then
                if i < 134 then
                  if i < 133 then [(1387,12,[5]),(75181,13,[5,7]),(129006853,12,[]),(18306817,4,[]),(40543,10,[]),(9195517,6,[]),(2866731121,6,[3]),(156749220769,1,[])] else [(3515137,19,[13]),(133,9,[3]),(1073911,14,[]),(632035201,4,[]),(217963513,3,[]),(106667101,1,[1]),(4350967,7,[1]),(66042273259,1,[])]
                else
                  if i < 135 then [(179170711,5,[1,5]),(4295497,14,[9]),(27493,9,[3]),(130022401,4,[]),(29228833,7,[]),(56885017,4,[]),(137437872127,9,[]),(529696729,1,[1]),(4065079,1,[])] else [(44311,7,[7]),(47068479457,4,[1]),(526231,11,[5,11]),(2366563,2,[]),(17182591,6,[])]
              else
                if i < 138 then
                  if i < 137 then [(889,28,[1,5,9,11,17]),(847261,4,[1]),(6913,6,[]),(4782439,4,[]),(2104771,5,[]),(39506281,4,[])] else [(32767,11,[]),(308295907,12,[])]
                else
                  if i < 139 then [(3670009,19,[]),(2130702241,14,[]),(151895047,15,[]),(116522119,7,[1,7]),(3758096383,8,[]),(134692009,2,[]),(588365473,1,[])] else [(64897,5,[1]),(13921603,5,[3]),(444409,4,[]),(734196223,6,[]),(11524487431,6,[]),(39845887,6,[])]
          else
            if i < 148 then
              if i < 144 then
                if i < 142 then
                  if i < 141 then [(741343,24,[7,11]),(253317121,13,[11,13]),(408517,9,[9]),(269383129,7,[]),(4745319043,5,[]),(45993631,6,[])] else [(130159,14,[1,7]),(65401,21,[3,9,13]),(620755771,15,[5,7]),(40734769057,4,[]),(376545823,13,[]),(157839086623,2,[])]
                else
                  if i < 143 then [(117440281,11,[3]),(1518338047,15,[]),(8797482121,3,[]),(55111,7,[1,5,7]),(68730217,4,[]),(2115864631,4,[]),(24103518847,6,[])] else [(46327,19,[13]),(3555307,16,[13]),(870636313,12,[]),(35461974409,14,[1,5]),(79004401,11,[]),(1440560929,9,[3,7]),(1147,3,[1]),(11767071907,3,[]),(16207,1,[1]),(111671047,6,[5])]
              else
                if i < 146 then
                  if i < 145 then [(2466721,16,[7,9]),(36037,16,[1,5]),(5148907,14,[5]),(75932723203,9,[]),(2454182011,2,[]),(9796817539,1,[])] else [(16252897,13,[1]),(20367540223,11,[]),(18489307,7,[]),(1651,6,[1]),(516026527,2,[1]),(8444287,12,[]),(8662657,7,[1,5])]
                else
                  if i < 147 then [(1048573,23,[11,23]),(22987,18,[9]),(536866807,16,[]),(3409,18,[3,11]),(33292033,24,[23]),(8071051,13,[7,9]),(33058603,4,[]),(9446534491,7,[]),(150678863593,1,[]),(7927,6,[]),(322681,1,[]),(33059653663,6,[])] else [(109081,13,[3]),(116522881,10,[]),(65407,10,[]),(8838261343,3,[]),(12051271681,2,[])]
            else
              if i < 152 then
                if i < 150 then
                  if i < 149 then [(3381871,9,[3,7,9]),(55117,7,[1]),(2636219263,6,[]),(14489372983,5,[])] else [(233044111,8,[]),(611742871,1,[]),(355063,8,[7]),(388693428043,3,[3]),(11398561,2,[]),(79004407,6,[]),(22642357,1,[])]
                else
                  if i < 151 then [(72187,9,[9]),(5840519401,3,[]),(108331,2,[1]),(2065853893,14,[3,7]),(2616108521011,3,[]),(186896795647,8,[])] else [(151,31,[5]),(2941767841,1,[]),(8910798841,3,[1])]
              else
                if i < 154 then
                  if i < 153 then [(7933,14,[3,7]),(735444961,7,[7]),(4921,4,[3]),(371686080439,3,[3])] else [(1321868059,4,[]),(39187073953,1,[]),(538766131,5,[]),(2491579,1,[]),(8322811,3,[3])]
                else
                  if i < 155 then [(16660279,8,[1]),(2413,12,[]),(934803721,12,[]),(8521164783583,14,[]),(11407351,1,[]),(10377247,6,[]),(33485311,7,[1,3]),(40735002751,6,[]),(6777907,1,[1]),(11466924361,3,[3]),(29679848311,7,[7])] else [(23538433,12,[]),(1159,6,[5]),(83007361,10,[1])]
        else
          if i < 172 then
            if i < 164 then
              if i < 160 then
                if i < 158 then
                  if i < 157 then [(94136773813,2,[]),(3382381,6,[3])] else [(2965471,23,[9]),(1979041,24,[23]),(1763683,15,[]),(17821457479,6,[]),(136364134561,4,[]),(2087473,10,[]),(12146611531,3,[]),(40453884511,1,[]),(24292290691,2,[]),(1663,6,[]),(179371,1,[]),(12437593317769,1,[])]
                else
                  if i < 159 then [(149503,39,[23]),(14039341,8,[]),(1087741,16,[5]),(1171620217,3,[]),(54985411291,3,[]),(777484957,6,[]),(1059406651,1,[])] else [(29212543,19,[]),(8419201,18,[]),(5166241,7,[7]),(364845727,2,[]),(47117377,7,[]),(577459,2,[])]
              else
                if i < 162 then
                  if i < 161 then [(20595463,13,[7]),(132239761,12,[3,9]),(9372733477,7,[]),(905588833,9,[3]),(469758457,8,[]),(115914689923,9,[]),(27429691,3,[1,3]),(6937,3,[1]),(32251903,6,[]),(2449454191,4,[1]),(77070463,6,[]),(361026763,1,[])] else [(13213,14,[]),(3036521857,5,[]),(111103,8,[]),(269233,2,[]),(2036614393729,1,[])]
                else
                  if i < 163 then [(4811581,13,[1,5]),(308641,18,[5,17]),(48975031,11,[5]),(1806014689,6,[]),(57968863,10,[])] else [(4681,21,[3,5]),(27271,8,[1,5]),(8169964321,8,[7]),(153970591,9,[3]),(188388835291,3,[]),(1567200991,8,[5]),(1032052927,3,[1]),(9876511,6,[]),(22575103,6,[])]
            else
              if i < 168 then
                if i < 166 then
                  if i < 165 then [(1766953,14,[]),(214267,3,[]),(2064113473,6,[]),(16981,6,[1])] else [(8419207,20,[]),(7146734209,8,[]),(1272971263,13,[]),(5287470283,7,[]),(137940153529,6,[]),(1287455971,3,[3])]
                else
                  if i < 167 then [(216479383,6,[]),(1440545641,9,[]),(131941,12,[1,9]),(88267,3,[]),(1478510303713,5,[]),(1470884011,3,[])] else [(56893,22,[]),(3428827,8,[]),(80829513601,4,[]),(19023457,6,[]),(9196807,9,[5]),(2568441981419527,6,[])]
              else
                if i < 170 then
                  if i < 169 then [(1820671,16,[3,5]),(188301121,10,[])] else [(1373641,2,[]),(2473021,1,[1]),(524257,6,[])]
                else
                  if i < 171 then [(741373,21,[]),(135961,12,[3,11]),(1800040897,5,[5]),(23558779,2,[]),(4745835631,2,[]),(11837581,1,[1])] else [(6697,18,[]),(4932594943,9,[3]),(872647,10,[]),(9492991,7,[]),(4134643,4,[]),(9709,2,[1]),(903047971,7,[5,7]),(73499497,4,[]),(452794633,1,[]),(20067117847,3,[1])]
          else
            if i < 180 then
              if i < 176 then
                if i < 174 then
                  if i < 173 then [(3937,19,[1,13]),(859152841,1,[]),(449972641,6,[]),(226168993,3,[]),(116916223,6,[]),(1755578257,2,[1])] else [(1410793,17,[3,7]),(66584449,16,[]),(19686103,3,[]),(315679319203,2,[]),(1131297448321,1,[])]
                else
                  if i < 175 then [(5091590143,13,[]),(519568417,6,[]),(11550861793,2,[]),(1280559253,1,[]),(66570754051,1,[]),(899809321,2,[]),(1459375669,2,[]),(612366631,6,[])] else [(1748641,7,[1,7]),(481034895361,6,[]),(38741562529,2,[]),(9211,7,[5]),(41198649721,7,[1]),(633334921,7,[1]),(261438842689,7,[]),(30064711903,10,[]),(4693,3,[]),(39331,1,[]),(63963007,8,[1,5])]
              else
                if i < 178 then
                  if i < 177 then [(3439,19,[9]),(29359897,16,[5]),(427,9,[1,9]),(182542687,6,[5])] else [(1994623,20,[7,11]),(2121127,21,[1]),(11767057,12,[1,5]),(8069827,3,[]),(115184008609,2,[]),(523261,6,[3]),(271505371,1,[]),(23881321,4,[])]
                else
                  if i < 179 then [(24605959,8,[]),(67876351,7,[5]),(2490349,2,[]),(294601,1,[]),(874411,1,[])] else [(18834857953,5,[]),(11940751,7,[]),(44857,2,[]),(1797035683,2,[]),(219553,2,[]),(27054967,6,[])]
            else
              if i < 184 then
                if i < 182 then
                  if i < 181 then [(79167337,10,[]),(109867,14,[]),(54118039,5,[1,3]),(2852293,2,[]),(2513548567,1,[])] else [(181,34,[3,5,7,9,11,17,23,31]),(4699,32,[1,3,15]),(226439329,1,[]),(11681049727,11,[5,9]),(4224511,6,[5])]
                else
                  if i < 183 then [(295609,4,[]),(38884793929,4,[]),(29359903,7,[]),(433,7,[3]),(20367379369,4,[])] else [(4816873,17,[]),(1834993,15,[]),(2227695463,9,[]),(82365797269,1,[])]
              else
                if i < 186 then
                  if i < 185 then [(216449281,6,[1,3,5]),(20366205193,5,[]),(1262961151,10,[3]),(13854592513,1,[]),(192984185731,2,[]),(6777937,2,[]),(4453742929,1,[])] else [(5636641,19,[1]),(1033114177,11,[5]),(116518903,10,[]),(440941,9,[3,9]),(1254194977,2,[]),(40424584807,1,[1])]
                else
                  if i < 187 then [(2147483647,26,[]),(306181783,5,[]),(2545792033,5,[]),(17225563,3,[3]),(265780321,9,[]),(556721449,4,[]),(6811573,7,[3,7]),(5189611,4,[]),(31561,4,[]),(1065315721,2,[1]),(72223,6,[])] else [(23548755931,7,[]),(4860673921,4,[]),(6073351807,9,[9])]
      else
        if i < 219 then
          if i < 203 then
            if i < 195 then
              if i < 191 then
                if i < 189 then
                  [(322723,12,[]),(65011447,18,[5,9]),(5700649,5,[3]),(154051,3,[1]),(289591,2,[]),(126943,6,[]),(3489841,6,[])]
                else
                  if i < 190 then [(255353533,9,[]),(56251297,4,[]),(2083489,2,[]),(223816387,2,[])] else [(253951,19,[1,5,7,17]),(16836517,21,[21]),(648523,6,[]),(379518967,17,[]),(574729,7,[1]),(460783780393,6,[]),(307509327703,6,[]),(1224734359,1,[]),(66977281,1,[])]
              else
                if i < 193 then
                  if i < 192 then [(47077249,12,[]),(13415137,2,[]),(8059801,7,[]),(591658897,4,[]),(2224167927493,4,[]),(4099432591,1,[]),(365016439,1,[])] else [(64503427,16,[1,13]),(1447,25,[]),(37591,13,[1,7,13]),(607576063,13,[3]),(4597759,8,[1,7]),(1433365561,7,[1]),(57968893,11,[7]),(128958721,2,[1]),(124939,2,[])]
                else
                  if i < 194 then [(57598458121,8,[]),(46879,4,[]),(9861071329,5,[]),(41306761,2,[1]),(515124481,1,[]),(870623311,1,[])] else [(1951,19,[3,7,11,17]),(55833889,19,[7,9]),(138531361,3,[]),(5883282817,4,[]),(1155547,3,[]),(70705635703,9,[3])]
            else
              if i < 199 then
                if i < 197 then
                  if i < 196 then [(636452863,12,[]),(149791,13,[7]),(28796002303,7,[]),(8227,2,[1]),(183859201,6,[1]),(139185217,6,[])] else [(1178641,15,[3,7]),(8658943,9,[7]),(252451,3,[1]),(45887263,16,[3]),(134688553,1,[])]
                else
                  if i < 198 then [(9458881,6,[]),(306151423,8,[]),(2067433,9,[3]),(3276751,6,[]),(1735163197,5,[1,5]),(529703569,2,[]),(651756139201,1,[]),(15272749530889,1,[])] else [(18019,12,[1]),(1241504179,11,[]),(176149,5,[]),(34288894087,2,[])]
              else
                if i < 201 then
                  if i < 200 then [(524287,27,[1,5]),(16646017,18,[1,9]),(3640201,11,[11]),(4024231,6,[1]),(73993,1,[]),(3709276696003,1,[]),(5598026593,1,[])] else [(27559,11,[1,3]),(1957,8,[]),(64699717,2,[1]),(340807,2,[1]),(9673237179493,1,[]),(2366631259,3,[1])]
                else
                  if i < 202 then [(703,7,[3,7]),(3491611,2,[]),(116916001,3,[])] else [(1202743,25,[3]),(11524290961,4,[]),(3967,11,[1,5,9]),(58701823,9,[7]),(17821563697,3,[])]
          else
            if i < 211 then
              if i < 207 then
                if i < 205 then
                  if i < 204 then [(40363,7,[]),(44881,5,[]),(349876633,8,[]),(2093041,6,[])] else [(23230224649,22,[]),(1691191,7,[1]),(269384197,16,[13]),(11769343,6,[]),(39109,1,[]),(37603,1,[])]
                else
                  if i < 206 then [(134239,15,[3,7]),(7019671,8,[1]),(543871,11,[1,3,11]),(9721142857,3,[]),(213334141,1,[]),(8522758417,6,[])] else [(23047,5,[1]),(528476241991,2,[]),(1963,5,[]),(28120489,1,[]),(179671,6,[]),(8675637174487,2,[]),(1191703,6,[])]
              else
                if i < 209 then
                  if i < 208 then [(9875551,9,[3]),(44383,26,[3,15,23]),(466091143,6,[]),(2405791,12,[1,9]),(10244473843,5,[]),(154321,8,[1]),(15769,2,[]),(255850531,1,[]),(2175373,10,[])] else [(1032056737,7,[1]),(19705607353,9,[]),(8491,7,[1,3]),(314209,3,[]),(874441,1,[1])]
                else
                  if i < 210 then [(1213,15,[]),(28321,15,[]),(65971,16,[1,7,9,15]),(44887,12,[]),(1052401,11,[3,7,9,11]),(158334523,5,[]),(327660127,8,[]),(48755627737,8,[]),(3471037,1,[1]),(5027096983,1,[]),(716334631,4,[]),(7371776584033,1,[])] else [(94150561,13,[1]),(24487519,7,[5])]
            else
              if i < 215 then
                if i < 213 then
                  if i < 212 then [(370687,25,[1,9,13,25]),(63463,25,[]),(105631,9,[]),(20366433379,2,[]),(5027239,3,[]),(66213007,3,[1]),(4231729189,5,[]),(44687289721,1,[]),(57189830641,6,[]),(6522697,1,[])] else [(33938173,13,[]),(14110177,2,[]),(19595507713,2,[]),(3774771934702729,5,[3]),(4336237,1,[])]
                else
                  if i < 214 then [(68718821377,9,[9]),(14914915687,4,[]),(556737289,16,[1,3,5,7]),(42883,1,[])] else [(66120391,6,[]),(888546991,5,[]),(7055071,9,[7,9])]
              else
                if i < 217 then
                  if i < 216 then [(602113,13,[7]),(16279,27,[9,21]),(1995163,3,[3]),(34120009507,6,[]),(16776553,1,[]),(660934921,1,[])] else [(4576699,9,[5]),(2820703,11,[3]),(31591,3,[3]),(108397,1,[])]
                else
                  if i < 218 then [(532672417,8,[]),(217,18,[1,9]),(7747,5,[1]),(2174881,7,[7]),(9253,3,[]),(47354881,2,[])] else [(18541,15,[7,9,13,15])]
        else
          if i < 235 then
            if i < 227 then
              if i < 223 then
                if i < 221 then
                  if i < 220 then [(133168771,11,[11]),(18793,16,[3]),(8251,16,[5,9,15]),(68182084489,6,[]),(432943,2,[]),(1755211,3,[])] else [(1082281,7,[]),(1744921,16,[1]),(38272951,5,[5]),(120224580361,4,[]),(1215159241,1,[]),(8321304577,4,[]),(192826786177,4,[]),(535764991,6,[]),(32024557,1,[])]
                else
                  if i < 222 then [(180070633,5,[]),(4237,6,[]),(499711,14,[7]),(13993471,13,[13]),(22565623,10,[3]),(1233108001,6,[1,3,5]),(1811514409,2,[])] else [(28984447,10,[1,9]),(409603,5,[]),(2594809,4,[3]),(429497617,2,[]),(31597,1,[]),(266286886903,6,[3])]
              else
                if i < 225 then
                  if i < 224 then [(223,33,[3,19]),(27331,22,[9,21]),(32505727,10,[]),(2580001,15,[3,5]),(1799948833,9,[3]),(7022294491,8,[3]),(54418027,2,[])] else [(189759487,13,[]),(589321,9,[1,9]),(539623,2,[]),(43609717,5,[]),(45130777,2,[]),(3527527,6,[]),(365074453,6,[])]
                else
                  if i < 226 then [(1297393,9,[3]),(10112563321,4,[]),(4160741383,7,[]),(554095777,7,[]),(353131,4,[3]),(40132828471,1,[]),(393135455941,6,[]),(262363444411,7,[7]),(7419985921,8,[])] else [(89833,15,[15]),(16660351,9,[]),(154591,6,[3]),(14399497993,1,[])]
            else
              if i < 231 then
                if i < 229 then
                  if i < 228 then [(8062849,14,[3,9]),(7074913,11,[3,7,11]),(5189401,7,[]),(156764809219,5,[]),(4977258809599,7,[]),(3436625461,1,[])] else [(134692099,13,[1,7]),(1007491,6,[]),(24073,2,[]),(4811647,8,[]),(7995331,5,[5]),(1399867639,1,[]),(536797111,6,[5])]
                else
                  if i < 230 then [(455041,26,[3,9,21]),(9152191,7,[3,5,7]),(3995647,6,[])] else [(11023,17,[7,11,15]),(289633,15,[]),(264031,11,[]),(877789147,2,[]),(6072126217,2,[]),(8521148022883,1,[]),(77287,1,[1]),(250477,1,[1])]
              else
                if i < 233 then
                  if i < 232 then [(1417879,12,[11]),(11682390619,7,[]),(871843711,2,[]),(118720072567,5,[]),(2115855433,1,[])] else [(574771,6,[]),(16969087,17,[1,9]),(2820217,5,[5]),(2029567,6,[5]),(8522760703,6,[]),(1493431,1,[])]
                else
                  if i < 234 then [(62983,21,[]),(4249,28,[7,11,13,15]),(5704459,11,[3,5,7]),(249727,12,[9]),(585735841,2,[1])] else [(37633,25,[]),(1224596353,4,[]),(367718497,3,[]),(31609,1,[]),(19593019321,8,[])]
          else
            if i < 243 then
              if i < 239 then
                if i < 237 then
                  if i < 236 then [(9271,21,[1,3,15]),(63487,22,[]),(13962361,16,[15]),(27060043,17,[]),(7634306129503,2,[]),(55973737,1,[])] else [(487,27,[5]),(33554167,19,[5]),(2199370417,5,[1])]
                else
                  if i < 238 then [(18986881,14,[3]),(34631209,14,[]),(15799,4,[]),(1188973,9,[]),(18811,2,[]),(599855243263,6,[])] else [(67108351,15,[3,15]),(2942209,20,[5]),(991,25,[3,11]),(11533,19,[]),(182537227,7,[1,5]),(33291121,5,[5]),(225762439,2,[1]),(65749,2,[1]),(150866047,6,[5])]
              else
                if i < 241 then
                  if i < 240 then [(44917,18,[1]),(2389759,2,[1]),(4302379,1,[])] else [(138542953,5,[]),(14328677353,3,[]),(9864961123,2,[]),(59659324039,1,[])]
                else
                  if i < 242 then [(1864368001,2,[1]),(2840557,2,[]),(2199002152993,5,[]),(192820348801,1,[]),(78553,6,[3]),(13045213,2,[])] else [(2080366303,10,[7]),(871854013,8,[]),(7200165409,6,[]),(460732521727,2,[]),(238572535681,1,[])]
            else
              if i < 247 then
                if i < 245 then
                  if i < 244 then [(18817,11,[1,5]),(33877,8,[]),(9796509661,8,[1]),(45198817,4,[]),(6219828937,2,[])] else [(66571993057,3,[]),(2006989,2,[]),(16259773,5,[]),(19864184671,6,[]),(2545937671,6,[]),(117440383,6,[]),(158025577,1,[])]
                else
                  if i < 246 then [(150343,26,[3]),(13424227,12,[9]),(1878523903,10,[]),(1046413,9,[]),(31369,1,[]),(602143,6,[])] else [(4513,8,[]),(224403031,7,[]),(3480361,1,[])]
              else
                if i < 249 then
                  if i < 248 then [(247,8,[]),(450756589,4,[])] else [(11041,14,[3]),(324289,11,[5,7]),(759163051,7,[]),(931923841,4,[]),(266286399487,11,[1,5]),(1113848641,6,[1,3])]
                else
                  if i < 250 then [(2257,17,[1,5]),(1291393,7,[7]),(155188027,6,[]),(7337983,11,[]),(2529479857,7,[]),(348877699,4,[]),(681463,1,[])] else [(79004257,11,[]),(22982563,11,[3]),(556924321,14,[1]),(699941611,4,[]),(593229463,2,[])]
  let row (N t : ℕ) : List Hit :=
    if 64*N+1 < 2*t then [] else
      match (rowsAt (t%251)).find? (fun v => v.1 == t) with
      | none => rawRow N t
      | some v =>
        if v.1 = t ∧ 64*N+1 < 2^(v.2.1+1)*t then
          v.2.2.filterMap (fun b =>
            let q := 2^b*t-1
            if 1 ≤ b ∧ N ≤ q ∧ q ≤ 64*N then some (q,t,b) else none)
        else rawRow N t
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
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ X : ℕ → St → Finset ℕ → Prop, X = Model →
    (∀ (fuel : ℕ) (s : St), accepted fuel s = true → ∀ a, 64 ≤ a → ∀ R, ¬X a s R) ∧
    (∀ (s v w : St) (h : Hit), step s = .inr (.inr (h,v,w)) →
      (∀ a, 64 ≤ a → ∀ R, ¬X a v R) → (∀ a, 64 ≤ a → ∀ R, ¬X a w R) →
      ∀ a, 64 ≤ a → ∀ R, ¬X a s R) := by
  intro Hit St Step buckets hint proper small screen subProducts start rawRow rowsAt row hits label lower firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted oddPart Capacity StateBalance Eligible Model X hX
  subst X
  constructor
  · intro fuel s checked a ha R hR
    exact @proof_accepted_impossible hint rowsAt checkedRowCatalog a fuel s R ha checked hR
  · intro s v w h edge left right a ha R hR
    have moved := @proof_move hint rowsAt checkedRowCatalog a ha s ⟨R,hR⟩
    change (match step s with
      | .inl _ => False
      | .inr (.inl u) => ∃ T, Model a u T
      | .inr (.inr (_,u,z)) => (∃ T, Model a u T) ∨ (∃ T, Model a z T)) at moved
    rw [edge] at moved
    rcases moved with ⟨T,hT⟩ | ⟨T,hT⟩
    · exact left a ha T hT
    · exact right a ha T hT

variable (X : ℕ → (ℕ × List ℕ × ℕ) → Finset ℕ → Prop)
variable (hX : X = (
  let St := ℕ × List ℕ × ℕ
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  Model))
include hX

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case0 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8,[19,19,181],19) R :=
  (tree_rules X hX).1 2 (8,[19,19,181],19) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case1 : ∀ a, 64 ≤ a → ∀ R, ¬X a (32,[19,19,181,7],22) R :=
  (tree_rules X hX).1 3 (32,[19,19,181,7],22) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case2 : ∀ a, 64 ≤ a → ∀ R, ¬X a (38,[19,19,181,7,31],27) R :=
  (tree_rules X hX).1 4 (38,[19,19,181,7,31],27) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case3 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74,[19,181,7,31,37],28) R :=
  (tree_rules X hX).1 4 (74,[19,181,7,31,37],28) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case4 : ∀ a, 64 ≤ a → ∀ R, ¬X a (128,[19,181,7,31,73],29) R :=
  (tree_rules X hX).1 6 (128,[19,181,7,31,73],29) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case5 : ∀ a, 64 ≤ a → ∀ R, ¬X a (224,[19,181,7,31,73,127],36) R :=
  (tree_rules X hX).1 7 (224,[19,181,7,31,73,127],36) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case6 : ∀ a, 64 ≤ a → ∀ R, ¬X a (992,[19,181,31,73,127,223],41) R :=
  (tree_rules X hX).1 4 (992,[19,181,31,73,127,223],41) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case7 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[19,181,73,127,223,991],46) R :=
  (tree_rules X hX).1 4 (1448,[19,181,73,127,223,991],46) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case8 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[19,73,127,223,991,1447],49) R :=
  (tree_rules X hX).1 2 (1784,[19,73,127,223,991,1447],49) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case9 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44384,[19,73,127,991,1447,1783],52) R :=
  (tree_rules X hX).1 8 (44384,[19,73,127,991,1447,1783],52) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case10 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[127,991,1447,1783,44383],57) R :=
  (tree_rules X hX).1 6 (131072,[127,991,1447,1783,44383],57) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case11 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[127,991,1447,1783,44383,131071],74) R :=
  (tree_rules X hX).1 8 (131072,[127,991,1447,1783,44383,131071],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case12 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44384,[127,991,1447,1783,44383],57) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case10 X hX) (case11 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case13 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37658,[19,73,127,991,1447,1783],52) R :=
  (tree_rules X hX).2 _ _ _ (44383,1387,5) (by rfl) (case9 X hX) (case12 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case14 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37658,[73,127,1447,1783,37657],53) R :=
  (tree_rules X hX).1 5 (37658,[73,127,1447,1783,37657],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case15 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[19,73,127,991,1447,1783],52) R :=
  (tree_rules X hX).2 _ _ _ (37657,18829,1) (by rfl) (case13 X hX) (case14 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case16 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[19,73,127,223,991,1447],49) R :=
  (tree_rules X hX).2 _ _ _ (1783,223,3) (by rfl) (case8 X hX) (case15 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case17 : ∀ a, 64 ≤ a → ∀ R, ¬X a (992,[19,181,73,127,223,991],46) R :=
  (tree_rules X hX).2 _ _ _ (1447,181,3) (by rfl) (case7 X hX) (case16 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case18 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[19,181,31,73,127,223],41) R :=
  (tree_rules X hX).2 _ _ _ (991,31,5) (by rfl) (case6 X hX) (case17 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case19 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3968,[181,31,73,127,223,607],46) R :=
  (tree_rules X hX).1 4 (3968,[181,31,73,127,223,607],46) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case20 : ∀ a, 64 ≤ a → ∀ R, ¬X a (5792,[181,73,127,223,607,3967],53) R :=
  (tree_rules X hX).1 6 (5792,[181,73,127,223,607,3967],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case21 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7934,[73,127,223,607,3967,5791],58) R :=
  (tree_rules X hX).1 6 (7934,[73,127,223,607,3967,5791],58) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case22 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[73,127,223,607,5791,7933],59) R :=
  (tree_rules X hX).1 4 (19424,[73,127,223,607,5791,7933],59) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case23 : ∀ a, 64 ≤ a → ∀ R, ¬X a (46328,[73,127,223,5791,7933,19423],64) R :=
  (tree_rules X hX).1 6 (46328,[73,127,223,5791,7933,19423],64) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case24 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63464,[73,127,223,7933,19423,46327],67) R :=
  (tree_rules X hX).1 12 (63464,[73,127,223,7933,19423,46327],67) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case25 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63464,[73,127,223,19423,46327,63463],70) R :=
  (tree_rules X hX).1 10 (63464,[73,127,223,19423,46327,63463],70) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case26 : ∀ a, 64 ≤ a → ∀ R, ¬X a (46328,[73,127,223,7933,19423,46327],67) R :=
  (tree_rules X hX).2 _ _ _ (63463,7933,3) (by rfl) (case24 X hX) (case25 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case27 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[73,127,223,5791,7933,19423],64) R :=
  (tree_rules X hX).2 _ _ _ (46327,5791,3) (by rfl) (case23 X hX) (case26 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case28 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18542,[73,127,223,607,5791,7933],59) R :=
  (tree_rules X hX).2 _ _ _ (19423,607,5) (by rfl) (case22 X hX) (case27 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case29 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18542,[223,607,5791,7933,18541],60) R :=
  (tree_rules X hX).1 5 (18542,[223,607,5791,7933,18541],60) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case30 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7934,[73,127,223,607,5791,7933],59) R :=
  (tree_rules X hX).2 _ _ _ (18541,9271,1) (by rfl) (case28 X hX) (case29 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case31 : ∀ a, 64 ≤ a → ∀ R, ¬X a (5792,[73,127,223,607,3967,5791],58) R :=
  (tree_rules X hX).2 _ _ _ (7933,3967,1) (by rfl) (case21 X hX) (case30 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case32 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3968,[181,73,127,223,607,3967],53) R :=
  (tree_rules X hX).2 _ _ _ (5791,181,5) (by rfl) (case20 X hX) (case31 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case33 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[181,31,73,127,223,607],46) R :=
  (tree_rules X hX).2 _ _ _ (3967,31,7) (by rfl) (case19 X hX) (case32 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case34 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[181,31,73,127,607,1783],49) R :=
  (tree_rules X hX).1 5 (23168,[181,31,73,127,607,1783],49) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case35 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37634,[31,73,127,607,1783,23167],56) R :=
  (tree_rules X hX).1 8 (37634,[31,73,127,607,1783,23167],56) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case36 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[73,127,1783,23167,37633],57) R :=
  (tree_rules X hX).1 6 (131072,[73,127,1783,23167,37633],57) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case37 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[73,127,1783,23167,37633,131071],74) R :=
  (tree_rules X hX).1 3 (260318,[73,127,1783,23167,37633,131071],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case38 : ∀ a, 64 ≤ a → ∀ R, ¬X a (520634,[127,23167,37633,131071,260317],75) R :=
  (tree_rules X hX).1 9 (520634,[127,23167,37633,131071,260317],75) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case39 : ∀ a, 64 ≤ a → ∀ R, ¬X a (520634,[127,23167,37633,131071,520633],76) R :=
  (tree_rules X hX).1 6 (520634,[127,23167,37633,131071,520633],76) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case40 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[127,23167,37633,131071,260317],75) R :=
  (tree_rules X hX).2 _ _ _ (520633,260317,1) (by rfl) (case38 X hX) (case39 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case41 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[73,127,1783,23167,37633,131071],74) R :=
  (tree_rules X hX).2 _ _ _ (260317,130159,1) (by rfl) (case37 X hX) (case40 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case42 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,23167,37633,131071,228223],81) R :=
  (tree_rules X hX).1 1 (524288,[73,127,23167,37633,131071,228223],81) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case43 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[73,127,23167,37633,131071,228223,524287],100) R :=
  (tree_rules X hX).1 4 (741344,[73,127,23167,37633,131071,228223,524287],100) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case44 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[73,127,37633,131071,228223,524287,741343],105) R :=
  (tree_rules X hX).1 9 (741344,[73,127,37633,131071,228223,524287,741343],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case45 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,23167,37633,131071,228223,524287],100) R :=
  (tree_rules X hX).2 _ _ _ (741343,23167,5) (by rfl) (case43 X hX) (case44 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case46 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[73,127,23167,37633,131071,228223],81) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case42 X hX) (case45 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case47 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[73,127,1783,23167,37633,131071],74) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case41 X hX) (case46 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case48 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[127,1783,23167,37633,131071,149503],85) R :=
  (tree_rules X hX).1 7 (149504,[127,1783,23167,37633,131071,149503],85) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case49 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[73,127,1783,23167,37633,131071],74) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case47 X hX) (case48 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case50 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[73,127,1783,23167,37633],57) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case36 X hX) (case49 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case51 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[1783,23167,37633,74167],60) R :=
  (tree_rules X hX).1 3 (74168,[1783,23167,37633,74167],60) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case52 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37634,[73,127,1783,23167,37633],57) R :=
  (tree_rules X hX).2 _ _ _ (74167,9271,3) (by rfl) (case50 X hX) (case51 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case53 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[31,73,127,607,1783,23167],56) R :=
  (tree_rules X hX).2 _ _ _ (37633,18817,1) (by rfl) (case35 X hX) (case52 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case54 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,31,73,127,607,1783],49) R :=
  (tree_rules X hX).2 _ _ _ (23167,181,7) (by rfl) (case34 X hX) (case53 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case55 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).1 7 (131072,[181,31,73,127,1783,19423],54) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case56 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,73,127,1783,19423,131071],71) R :=
  (tree_rules X hX).1 3 (155384,[181,31,73,127,1783,19423,131071],71) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case57 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,73,127,1783,131071,155383],74) R :=
  (tree_rules X hX).1 10 (155384,[181,31,73,127,1783,131071,155383],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case58 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,31,73,127,1783,19423,131071],71) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case56 X hX) (case57 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case59 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,127,1783,19423,131071,149503],82) R :=
  (tree_rules X hX).1 7 (155384,[181,31,127,1783,19423,131071,149503],82) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case60 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,31,127,1783,131071,149503,155383],85) R :=
  (tree_rules X hX).1 1 (253952,[181,31,127,1783,131071,149503,155383],85) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case61 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,127,1783,131071,149503,155383,253951],98) R :=
  (tree_rules X hX).1 2 (370688,[181,127,1783,131071,149503,155383,253951],98) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case62 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,1783,131071,149503,155383,253951,370687],109) R :=
  (tree_rules X hX).1 4 (507902,[127,1783,131071,149503,155383,253951,370687],109) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case63 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,1783,131071,149503,155383,370687,507901],110) R :=
  (tree_rules X hX).1 7 (507902,[127,1783,131071,149503,155383,370687,507901],110) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case64 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[127,1783,131071,149503,155383,253951,370687],109) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case62 X hX) (case63 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case65 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,127,1783,131071,149503,155383,253951],98) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case61 X hX) (case64 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case66 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,127,1783,131071,149503,155383],85) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case60 X hX) (case65 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case67 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,31,127,131071,149503,155383,228223],92) R :=
  (tree_rules X hX).1 4 (253952,[181,31,127,131071,149503,155383,228223],92) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case68 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,127,131071,149503,155383,228223,253951],105) R :=
  (tree_rules X hX).1 3 (507902,[181,127,131071,149503,155383,228223,253951],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case69 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,127,131071,149503,155383,228223,507901],106) R :=
  (tree_rules X hX).1 1 (524288,[181,127,131071,149503,155383,228223,507901],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case70 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[181,127,131071,149503,155383,228223,507901,524287],125) R :=
  (tree_rules X hX).1 2 (1048574,[181,127,131071,149503,155383,228223,507901,524287],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case71 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33292034,[181,127,131071,149503,155383,228223,507901,1048573],126) R :=
  (tree_rules X hX).1 5 (33292034,[181,127,131071,149503,155383,228223,507901,1048573],126) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case72 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33292034,[181,149503,155383,228223,507901,1048573,33292033],127) R :=
  (tree_rules X hX).1 8 (33292034,[181,149503,155383,228223,507901,1048573,33292033],127) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case73 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[181,127,131071,149503,155383,228223,507901,1048573],126) R :=
  (tree_rules X hX).2 _ _ _ (33292033,16646017,1) (by rfl) (case71 X hX) (case72 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case74 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,127,131071,149503,155383,228223,507901,524287],125) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case70 X hX) (case73 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case75 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,127,131071,149503,155383,228223,507901],106) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case69 X hX) (case74 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case76 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,127,131071,149503,155383,228223,253951],105) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case68 X hX) (case75 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case77 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,131071,149503,155383,228223,253951,370687],116) R :=
  (tree_rules X hX).1 3 (524288,[127,131071,149503,155383,228223,253951,370687],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case78 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,131071,149503,155383,228223,253951,370687,524287],135) R :=
  (tree_rules X hX).1 3 (8126432,[127,131071,149503,155383,228223,253951,370687,524287],135) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case79 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[127,131071,149503,155383,228223,370687,524287,8126431],140) R :=
  (tree_rules X hX).1 3 (16777184,[127,131071,149503,155383,228223,370687,524287,8126431],140) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case80 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[127,131071,149503,155383,228223,370687,8126431,16777183],145) R :=
  (tree_rules X hX).1 4 (29212544,[127,131071,149503,155383,228223,370687,8126431,16777183],145) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case81 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[127,131071,149503,155383,370687,8126431,16777183,29212543],152) R :=
  (tree_rules X hX).1 5 (65011448,[127,131071,149503,155383,370687,8126431,16777183,29212543],152) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case82 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[127,131071,149503,155383,370687,16777183,29212543,65011447],155) R :=
  (tree_rules X hX).1 2 (67108352,[127,131071,149503,155383,370687,16777183,29212543,65011447],155) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case83 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189791744,[127,149503,155383,370687,16777183,29212543,65011447,67108351],164) R :=
  (tree_rules X hX).1 1 (189791744,[127,149503,155383,370687,16777183,29212543,65011447,67108351],164) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case84 : ∀ a, 64 ≤ a → ∀ R, ¬X a (536866808,[127,149503,155383,16777183,29212543,65011447,67108351,189791743],173) R :=
  (tree_rules X hX).1 2 (536866808,[127,149503,155383,16777183,29212543,65011447,67108351,189791743],173) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case85 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2080366304,[127,149503,155383,16777183,29212543,65011447,189791743,536866807],176) R :=
  (tree_rules X hX).1 4 (2080366304,[127,149503,155383,16777183,29212543,65011447,189791743,536866807],176) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case86 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2080366304,[127,149503,155383,16777183,29212543,189791743,536866807,2080366303],181) R :=
  (tree_rules X hX).1 4 (2080366304,[127,149503,155383,16777183,29212543,189791743,536866807,2080366303],181) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case87 : ∀ a, 64 ≤ a → ∀ R, ¬X a (536866808,[127,149503,155383,16777183,29212543,65011447,189791743,536866807],176) R :=
  (tree_rules X hX).2 _ _ _ (2080366303,65011447,5) (by rfl) (case85 X hX) (case86 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case88 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189791744,[127,149503,155383,16777183,29212543,65011447,67108351,189791743],173) R :=
  (tree_rules X hX).2 _ _ _ (536866807,67108351,3) (by rfl) (case84 X hX) (case87 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case89 : ∀ a, 64 ≤ a → ∀ R, ¬X a (151895048,[127,149503,155383,370687,16777183,29212543,65011447,67108351],164) R :=
  (tree_rules X hX).2 _ _ _ (189791743,370687,9) (by rfl) (case83 X hX) (case88 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case90 : ∀ a, 64 ≤ a → ∀ R, ¬X a (151895048,[155383,370687,16777183,29212543,65011447,67108351,151895047],167) R :=
  (tree_rules X hX).1 5 (151895048,[155383,370687,16777183,29212543,65011447,67108351,151895047],167) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case91 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[127,149503,155383,370687,16777183,29212543,65011447,67108351],164) R :=
  (tree_rules X hX).2 _ _ _ (151895047,18986881,3) (by rfl) (case89 X hX) (case90 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case92 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[127,131071,149503,155383,370687,16777183,29212543,65011447],155) R :=
  (tree_rules X hX).2 _ _ _ (67108351,131071,9) (by rfl) (case82 X hX) (case91 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case93 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33292034,[127,131071,149503,155383,370687,8126431,16777183,29212543],152) R :=
  (tree_rules X hX).2 _ _ _ (65011447,8126431,3) (by rfl) (case81 X hX) (case92 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case94 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33292034,[149503,155383,370687,8126431,16777183,29212543,33292033],153) R :=
  (tree_rules X hX).1 3 (33292034,[149503,155383,370687,8126431,16777183,29212543,33292033],153) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case95 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[127,131071,149503,155383,370687,8126431,16777183,29212543],152) R :=
  (tree_rules X hX).2 _ _ _ (33292033,16646017,1) (by rfl) (case93 X hX) (case94 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case96 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[127,131071,149503,155383,228223,370687,8126431,16777183],145) R :=
  (tree_rules X hX).2 _ _ _ (29212543,228223,7) (by rfl) (case80 X hX) (case95 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case97 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16252862,[127,131071,149503,155383,228223,370687,524287,8126431],140) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case79 X hX) (case96 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case98 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16252862,[127,131071,149503,155383,228223,370687,524287,16252861],141) R :=
  (tree_rules X hX).1 7 (16252862,[127,131071,149503,155383,228223,370687,524287,16252861],141) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case99 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,131071,149503,155383,228223,370687,524287,8126431],140) R :=
  (tree_rules X hX).2 _ _ _ (16252861,8126431,1) (by rfl) (case97 X hX) (case98 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case100 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,131071,149503,155383,228223,253951,370687,524287],135) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case78 X hX) (case99 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case101 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,149503,155383,228223,253951,370687,524287,4194271],140) R :=
  (tree_rules X hX).1 3 (4194272,[127,149503,155383,228223,253951,370687,524287,4194271],140) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case102 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,131071,149503,155383,228223,253951,370687,524287],135) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case100 X hX) (case101 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case103 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,131071,149503,155383,228223,253951,370687],116) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case77 X hX) (case102 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case104 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,131071,149503,155383,228223,370687,507901],117) R :=
  (tree_rules X hX).1 1 (507902,[127,131071,149503,155383,228223,370687,507901],117) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case105 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[127,131071,149503,155383,228223,253951,370687],116) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case103 X hX) (case104 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case106 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,127,131071,149503,155383,228223,253951],105) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case76 X hX) (case105 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case107 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,127,131071,149503,155383,228223],92) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case67 X hX) (case106 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case108 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,127,1783,131071,149503,155383],85) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case66 X hX) (case107 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case109 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,31,127,1783,19423,131071,149503],82) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case59 X hX) (case108 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case110 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,31,73,127,1783,19423,131071],71) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case58 X hX) (case109 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case111 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case55 X hX) (case110 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case112 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,73,127,1783,19423,92671],63) R :=
  (tree_rules X hX).1 10 (131072,[31,73,127,1783,19423,92671],63) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case113 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[31,73,127,1783,19423,92671,131071],80) R :=
  (tree_rules X hX).1 9 (155384,[31,73,127,1783,19423,92671,131071],80) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case114 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[31,73,127,1783,92671,131071,155383],83) R :=
  (tree_rules X hX).1 9 (253952,[31,73,127,1783,92671,131071,155383],83) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case115 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[73,127,1783,92671,131071,155383,253951],96) R :=
  (tree_rules X hX).1 4 (507902,[73,127,1783,92671,131071,155383,253951],96) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case116 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,1783,92671,131071,155383,507901],97) R :=
  (tree_rules X hX).1 1 (524288,[73,127,1783,92671,131071,155383,507901],97) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case117 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[73,127,1783,92671,131071,155383,507901,524287],116) R :=
  (tree_rules X hX).1 10 (1048574,[73,127,1783,92671,131071,155383,507901,524287],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case118 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[73,127,1783,92671,131071,155383,507901,1048573],117) R :=
  (tree_rules X hX).1 3 (4194272,[73,127,1783,92671,131071,155383,507901,1048573],117) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case119 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16660352,[73,127,1783,92671,155383,507901,1048573,4194271],122) R :=
  (tree_rules X hX).1 7 (16660352,[73,127,1783,92671,155383,507901,1048573,4194271],122) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case120 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16660352,[127,92671,155383,507901,1048573,4194271,16660351],129) R :=
  (tree_rules X hX).1 2 (16660352,[127,92671,155383,507901,1048573,4194271,16660351],129) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case121 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[73,127,1783,92671,155383,507901,1048573,4194271],122) R :=
  (tree_rules X hX).2 _ _ _ (16660351,130159,7) (by rfl) (case119 X hX) (case120 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case122 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[73,127,1783,92671,131071,155383,507901,1048573],117) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case118 X hX) (case121 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case123 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,1783,92671,131071,155383,507901,524287],116) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case117 X hX) (case122 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case124 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[73,127,1783,92671,131071,155383,507901],97) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case116 X hX) (case123 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case125 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[73,127,1783,92671,131071,155383,253951],96) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case115 X hX) (case124 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case126 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[127,92671,131071,155383,253951,260317],97) R :=
  (tree_rules X hX).1 2 (260318,[127,92671,131071,155383,253951,260317],97) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case127 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[73,127,1783,92671,131071,155383,253951],96) R :=
  (tree_rules X hX).2 _ _ _ (260317,130159,1) (by rfl) (case125 X hX) (case126 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case128 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,73,127,1783,92671,131071,155383],83) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case114 X hX) (case127 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case129 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[31,73,127,92671,131071,155383,228223],90) R :=
  (tree_rules X hX).1 3 (524288,[31,73,127,92671,131071,155383,228223],90) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case130 : ∀ a, 64 ≤ a → ∀ R, ¬X a (574802,[31,73,127,92671,131071,155383,228223,524287],109) R :=
  (tree_rules X hX).1 2 (574802,[31,73,127,92671,131071,155383,228223,524287],109) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case131 : ∀ a, 64 ≤ a → ∀ R, ¬X a (574802,[92671,131071,155383,228223,524287,574801],110) R :=
  (tree_rules X hX).1 11 (574802,[92671,131071,155383,228223,524287,574801],110) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case132 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[31,73,127,92671,131071,155383,228223,524287],109) R :=
  (tree_rules X hX).2 _ _ _ (574801,287401,1) (by rfl) (case130 X hX) (case131 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case133 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[31,73,127,92671,131071,155383,228223],90) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case129 X hX) (case132 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case134 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[73,127,92671,131071,155383,228223,253951],103) R :=
  (tree_rules X hX).1 5 (2965472,[73,127,92671,131071,155383,228223,253951],103) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case135 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[73,127,131071,155383,228223,253951,2965471],108) R :=
  (tree_rules X hX).1 3 (4194272,[73,127,131071,155383,228223,253951,2965471],108) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case136 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[73,127,155383,228223,253951,2965471,4194271],113) R :=
  (tree_rules X hX).1 4 (8126432,[73,127,155383,228223,253951,2965471,4194271],113) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case137 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[73,127,155383,228223,2965471,4194271,8126431],118) R :=
  (tree_rules X hX).1 8 (8126432,[73,127,155383,228223,2965471,4194271,8126431],118) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case138 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[73,127,155383,228223,253951,2965471,4194271],113) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case136 X hX) (case137 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case139 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[73,127,131071,155383,228223,253951,2965471],108) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case135 X hX) (case138 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case140 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[73,127,92671,131071,155383,228223,253951],103) R :=
  (tree_rules X hX).2 _ _ _ (2965471,92671,5) (by rfl) (case134 X hX) (case139 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case141 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,73,127,92671,131071,155383,228223],90) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case133 X hX) (case140 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case142 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[31,73,127,1783,92671,131071,155383],83) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case128 X hX) (case141 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case143 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[31,73,127,1783,19423,92671,131071],80) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case113 X hX) (case142 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case144 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[31,127,1783,19423,92671,131071,149503],91) R :=
  (tree_rules X hX).1 1 (253952,[31,127,1783,19423,92671,131071,149503],91) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case145 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,1783,19423,92671,131071,149503,253951],104) R :=
  (tree_rules X hX).1 5 (507902,[127,1783,19423,92671,131071,149503,253951],104) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case146 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,1783,19423,92671,131071,149503,507901],105) R :=
  (tree_rules X hX).1 1 (524288,[127,1783,19423,92671,131071,149503,507901],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case147 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[127,1783,19423,92671,131071,149503,507901,524287],124) R :=
  (tree_rules X hX).1 7 (1048574,[127,1783,19423,92671,131071,149503,507901,524287],124) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case148 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[127,1783,19423,92671,131071,149503,507901,1048573],125) R :=
  (tree_rules X hX).1 6 (1048574,[127,1783,19423,92671,131071,149503,507901,1048573],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case149 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,1783,19423,92671,131071,149503,507901,524287],124) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case147 X hX) (case148 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case150 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[127,1783,19423,92671,131071,149503,507901],105) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case146 X hX) (case149 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case151 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[127,1783,19423,92671,131071,149503,253951],104) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case145 X hX) (case150 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case152 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,127,1783,19423,92671,131071,149503],91) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case144 X hX) (case151 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case153 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[31,127,19423,92671,131071,149503,228223],98) R :=
  (tree_rules X hX).1 3 (253952,[31,127,19423,92671,131071,149503,228223],98) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case154 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,19423,92671,131071,149503,228223,253951],111) R :=
  (tree_rules X hX).1 3 (4194272,[127,19423,92671,131071,149503,228223,253951],111) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case155 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,19423,92671,149503,228223,253951,4194271],116) R :=
  (tree_rules X hX).1 3 (8126432,[127,19423,92671,149503,228223,253951,4194271],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case156 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[127,19423,92671,149503,228223,4194271,8126431],121) R :=
  (tree_rules X hX).1 6 (11861888,[127,19423,92671,149503,228223,4194271,8126431],121) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case157 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[127,19423,149503,228223,4194271,8126431,11861887],128) R :=
  (tree_rules X hX).1 7 (11861888,[127,19423,149503,228223,4194271,8126431,11861887],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case158 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,19423,92671,149503,228223,4194271,8126431],121) R :=
  (tree_rules X hX).2 _ _ _ (11861887,92671,7) (by rfl) (case156 X hX) (case157 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case159 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,19423,92671,149503,228223,253951,4194271],116) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case155 X hX) (case158 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case160 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[127,19423,92671,131071,149503,228223,253951],111) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case154 X hX) (case159 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case161 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[127,19423,131071,149503,228223,253951,2965471],116) R :=
  (tree_rules X hX).1 9 (2965472,[127,19423,131071,149503,228223,253951,2965471],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case162 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[127,19423,92671,131071,149503,228223,253951],111) R :=
  (tree_rules X hX).2 _ _ _ (2965471,92671,5) (by rfl) (case160 X hX) (case161 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case163 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,127,19423,92671,131071,149503,228223],98) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case153 X hX) (case162 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case164 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[31,127,1783,19423,92671,131071,149503],91) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case152 X hX) (case163 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case165 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[31,127,1783,92671,131071,149503,155383],94) R :=
  (tree_rules X hX).1 2 (524288,[31,127,1783,92671,131071,149503,155383],94) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case166 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[31,127,1783,92671,131071,149503,155383,524287],113) R :=
  (tree_rules X hX).1 6 (4194272,[31,127,1783,92671,131071,149503,155383,524287],113) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case167 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[31,127,1783,92671,149503,155383,524287,4194271],118) R :=
  (tree_rules X hX).1 5 (11861888,[31,127,1783,92671,149503,155383,524287,4194271],118) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case168 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[31,127,1783,149503,155383,524287,4194271,11861887],125) R :=
  (tree_rules X hX).1 6 (11861888,[31,127,1783,149503,155383,524287,4194271,11861887],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case169 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7074944,[31,127,1783,92671,149503,155383,524287,4194271],118) R :=
  (tree_rules X hX).2 _ _ _ (11861887,92671,7) (by rfl) (case167 X hX) (case168 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case170 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7074944,[127,92671,149503,155383,524287,4194271,7074943],125) R :=
  (tree_rules X hX).1 5 (7074944,[127,92671,149503,155383,524287,4194271,7074943],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case171 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[31,127,1783,92671,149503,155383,524287,4194271],118) R :=
  (tree_rules X hX).2 _ _ _ (7074943,55273,7) (by rfl) (case169 X hX) (case170 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case172 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[31,127,1783,92671,131071,149503,155383,524287],113) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case166 X hX) (case171 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case173 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126402,[31,127,1783,131071,149503,155383,524287,2965471],118) R :=
  (tree_rules X hX).1 7 (8126402,[31,127,1783,131071,149503,155383,524287,2965471],118) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case174 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126402,[127,1783,149503,155383,524287,2965471,8126401],119) R :=
  (tree_rules X hX).1 2 (8126402,[127,1783,149503,155383,524287,2965471,8126401],119) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case175 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7074944,[31,127,1783,131071,149503,155383,524287,2965471],118) R :=
  (tree_rules X hX).2 _ _ _ (8126401,4063201,1) (by rfl) (case173 X hX) (case174 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case176 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7074944,[127,131071,149503,155383,524287,2965471,7074943],125) R :=
  (tree_rules X hX).1 2 (7074944,[127,131071,149503,155383,524287,2965471,7074943],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case177 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[31,127,1783,131071,149503,155383,524287,2965471],118) R :=
  (tree_rules X hX).2 _ _ _ (7074943,55273,7) (by rfl) (case175 X hX) (case176 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case178 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[31,127,1783,92671,131071,149503,155383,524287],113) R :=
  (tree_rules X hX).2 _ _ _ (2965471,92671,5) (by rfl) (case172 X hX) (case177 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case179 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[31,127,1783,92671,131071,149503,155383],94) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case165 X hX) (case178 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case180 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[31,127,1783,19423,92671,131071,149503],91) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case164 X hX) (case179 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case181 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,73,127,1783,19423,92671,131071],80) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case143 X hX) (case180 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case182 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[31,73,127,1783,19423,92671],63) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case112 X hX) (case181 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case183 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case111 X hX) (case182 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case184 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,1783,19423,74167],57) R :=
  (tree_rules X hX).1 5 (155384,[181,31,1783,19423,74167],57) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case185 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,1783,74167,155383],60) R :=
  (tree_rules X hX).1 11 (155384,[181,31,1783,74167,155383],60) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case186 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,31,1783,19423,74167],57) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case184 X hX) (case185 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case187 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,1783,19423,74167,131071],74) R :=
  (tree_rules X hX).1 9 (228224,[181,31,1783,19423,74167,131071],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case188 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,31,19423,74167,131071,228223],81) R :=
  (tree_rules X hX).1 5 (253952,[181,31,19423,74167,131071,228223],81) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case189 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,19423,74167,131071,228223,253951],94) R :=
  (tree_rules X hX).1 11 (253952,[181,19423,74167,131071,228223,253951],94) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case190 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,19423,74167,131071,228223],81) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case188 X hX) (case189 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case191 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,1783,19423,74167,131071],74) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case187 X hX) (case190 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case192 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,31,1783,74167,131071,155383],77) R :=
  (tree_rules X hX).1 7 (253952,[181,31,1783,74167,131071,155383],77) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case193 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,1783,74167,131071,155383,253951],90) R :=
  (tree_rules X hX).1 1 (524288,[181,1783,74167,131071,155383,253951],90) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case194 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,1783,74167,131071,155383,253951,524287],109) R :=
  (tree_rules X hX).1 10 (524288,[181,1783,74167,131071,155383,253951,524287],109) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case195 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,1783,74167,131071,155383,253951],90) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case193 X hX) (case194 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case196 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,1783,74167,131071,155383,507901],91) R :=
  (tree_rules X hX).1 2 (507902,[181,1783,74167,131071,155383,507901],91) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case197 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,1783,74167,131071,155383,253951],90) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case195 X hX) (case196 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case198 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,1783,74167,131071,155383],77) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case192 X hX) (case197 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case199 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,31,74167,131071,155383,228223],84) R :=
  (tree_rules X hX).1 1 (524288,[181,31,74167,131071,155383,228223],84) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case200 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23724032,[181,31,74167,131071,155383,228223,524287],103) R :=
  (tree_rules X hX).1 4 (23724032,[181,31,74167,131071,155383,228223,524287],103) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case201 : ∀ a, 64 ≤ a → ∀ R, ¬X a (32505794,[31,74167,131071,155383,228223,524287,23724031],120) R :=
  (tree_rules X hX).1 7 (32505794,[31,74167,131071,155383,228223,524287,23724031],120) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case202 : ∀ a, 64 ≤ a → ∀ R, ¬X a (32505794,[74167,131071,155383,228223,23724031,32505793],121) R :=
  (tree_rules X hX).1 7 (32505794,[74167,131071,155383,228223,23724031,32505793],121) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case203 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[31,74167,131071,155383,228223,524287,23724031],120) R :=
  (tree_rules X hX).2 _ _ _ (32505793,16252897,1) (by rfl) (case201 X hX) (case202 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case204 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[31,74167,131071,155383,524287,23724031,29212543],127) R :=
  (tree_rules X hX).1 6 (29212544,[31,74167,131071,155383,524287,23724031,29212543],127) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case205 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23724032,[31,74167,131071,155383,228223,524287,23724031],120) R :=
  (tree_rules X hX).2 _ _ _ (29212543,228223,7) (by rfl) (case203 X hX) (case204 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case206 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[181,31,74167,131071,155383,228223,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (23724031,181,17) (by rfl) (case200 X hX) (case205 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case207 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[181,31,74167,131071,155383,228223,16777183],108) R :=
  (tree_rules X hX).1 9 (29212544,[181,31,74167,131071,155383,228223,16777183],108) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case208 : ∀ a, 64 ≤ a → ∀ R, ¬X a (607576064,[181,31,74167,131071,155383,16777183,29212543],115) R :=
  (tree_rules X hX).1 3 (607576064,[181,31,74167,131071,155383,16777183,29212543],115) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case209 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1518338048,[181,31,131071,155383,16777183,29212543,607576063],128) R :=
  (tree_rules X hX).1 6 (1518338048,[181,31,131071,155383,16777183,29212543,607576063],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case210 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1518338048,[31,131071,155383,16777183,29212543,607576063,1518338047],151) R :=
  (tree_rules X hX).1 6 (1518338048,[31,131071,155383,16777183,29212543,607576063,1518338047],151) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case211 : ∀ a, 64 ≤ a → ∀ R, ¬X a (607576064,[181,31,131071,155383,16777183,29212543,607576063],128) R :=
  (tree_rules X hX).2 _ _ _ (1518338047,181,23) (by rfl) (case209 X hX) (case210 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case212 : ∀ a, 64 ≤ a → ∀ R, ¬X a (29212544,[181,31,74167,131071,155383,16777183,29212543],115) R :=
  (tree_rules X hX).2 _ _ _ (607576063,74167,13) (by rfl) (case208 X hX) (case211 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case213 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[181,31,74167,131071,155383,228223,16777183],108) R :=
  (tree_rules X hX).2 _ _ _ (29212543,228223,7) (by rfl) (case207 X hX) (case212 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case214 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,31,74167,131071,155383,228223,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case206 X hX) (case213 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case215 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,31,74167,131071,155383,228223],84) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case199 X hX) (case214 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case216 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,31,1783,74167,131071,155383],77) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case198 X hX) (case215 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case217 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,31,1783,19423,74167,131071],74) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case191 X hX) (case216 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case218 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,31,1783,19423,74167],57) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case186 X hX) (case217 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case219 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,1783,19423,74167,92671],66) R :=
  (tree_rules X hX).1 7 (131072,[31,1783,19423,74167,92671],66) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case220 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,1783,19423,74167,92671,131071],83) R :=
  (tree_rules X hX).1 8 (131072,[31,1783,19423,74167,92671,131071],83) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case221 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[31,1783,19423,74167,92671],66) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case219 X hX) (case220 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case222 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[181,31,1783,19423,74167],57) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case218 X hX) (case221 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case223 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).2 _ _ _ (74167,9271,3) (by rfl) (case183 X hX) (case222 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case224 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,73,127,1783,19423,63487],65) R :=
  (tree_rules X hX).1 11 (149504,[181,73,127,1783,19423,63487],65) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case225 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,127,1783,19423,63487,149503],76) R :=
  (tree_rules X hX).1 7 (149504,[181,127,1783,19423,63487,149503],76) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case226 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,73,127,1783,19423,63487],65) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case224 X hX) (case225 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case227 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,73,127,1783,19423,63487,131071],82) R :=
  (tree_rules X hX).1 7 (228224,[181,73,127,1783,19423,63487,131071],82) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case228 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,73,127,19423,63487,131071,228223],89) R :=
  (tree_rules X hX).1 1 (370688,[181,73,127,19423,63487,131071,228223],89) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case229 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,19423,63487,131071,228223,370687],100) R :=
  (tree_rules X hX).1 2 (524288,[73,127,19423,63487,131071,228223,370687],100) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case230 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741374,[73,127,19423,63487,131071,228223,370687,524287],119) R :=
  (tree_rules X hX).1 3 (741374,[73,127,19423,63487,131071,228223,370687,524287],119) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case231 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741374,[73,127,19423,63487,131071,228223,524287,741373],120) R :=
  (tree_rules X hX).1 5 (741374,[73,127,19423,63487,131071,228223,524287,741373],120) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case232 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,19423,63487,131071,228223,370687,524287],119) R :=
  (tree_rules X hX).2 _ _ _ (741373,370687,1) (by rfl) (case230 X hX) (case231 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case233 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[73,127,19423,63487,131071,228223,370687],100) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case229 X hX) (case232 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case234 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,73,127,19423,63487,131071,228223],89) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case228 X hX) (case233 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case235 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,73,127,1783,19423,63487,131071],82) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case227 X hX) (case234 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case236 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,73,127,1783,63487,131071,155383],85) R :=
  (tree_rules X hX).1 5 (370688,[181,73,127,1783,63487,131071,155383],85) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case237 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[73,127,1783,63487,131071,155383,370687],96) R :=
  (tree_rules X hX).1 10 (370688,[73,127,1783,63487,131071,155383,370687],96) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case238 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[181,73,127,1783,63487,131071,155383],85) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case236 X hX) (case237 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case239 : ∀ a, 64 ≤ a → ∀ R, ¬X a (260318,[181,127,63487,131071,155383,260317],86) R :=
  (tree_rules X hX).1 4 (260318,[181,127,63487,131071,155383,260317],86) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case240 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,73,127,1783,63487,131071,155383],85) R :=
  (tree_rules X hX).2 _ _ _ (260317,130159,1) (by rfl) (case238 X hX) (case239 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case241 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,73,127,1783,19423,63487,131071],82) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case235 X hX) (case240 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case242 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,127,1783,19423,63487,131071,149503],93) R :=
  (tree_rules X hX).1 6 (149504,[181,127,1783,19423,63487,131071,149503],93) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case243 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,73,127,1783,19423,63487,131071],82) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case241 X hX) (case242 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case244 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,73,127,1783,19423,63487],65) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case226 X hX) (case243 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case245 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[73,127,1783,19423,63487,92671],74) R :=
  (tree_rules X hX).1 6 (228224,[73,127,1783,19423,63487,92671],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case246 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,19423,63487,92671,228223],81) R :=
  (tree_rules X hX).1 1 (524288,[73,127,19423,63487,92671,228223],81) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case247 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[73,127,19423,63487,92671,228223,524287],100) R :=
  (tree_rules X hX).1 1 (1048574,[73,127,19423,63487,92671,228223,524287],100) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case248 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[73,127,19423,63487,92671,228223,1048573],101) R :=
  (tree_rules X hX).1 4 (11861888,[73,127,19423,63487,92671,228223,1048573],101) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case249 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11861888,[73,127,19423,63487,228223,1048573,11861887],108) R :=
  (tree_rules X hX).1 7 (11861888,[73,127,19423,63487,228223,1048573,11861887],108) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case250 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[73,127,19423,63487,92671,228223,1048573],101) R :=
  (tree_rules X hX).2 _ _ _ (11861887,92671,7) (by rfl) (case248 X hX) (case249 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case251 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[73,127,19423,63487,92671,228223,524287],100) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case247 X hX) (case250 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case252 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[73,127,19423,63487,92671,228223],81) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case246 X hX) (case251 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case253 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[73,127,1783,19423,63487,92671],74) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case245 X hX) (case252 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case254 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[73,127,1783,63487,92671,155383],77) R :=
  (tree_rules X hX).1 4 (155384,[73,127,1783,63487,92671,155383],77) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case255 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[73,127,1783,19423,63487,92671],74) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case253 X hX) (case254 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case256 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[127,1783,19423,63487,92671,149503],85) R :=
  (tree_rules X hX).1 3 (149504,[127,1783,19423,63487,92671,149503],85) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case257 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[73,127,1783,19423,63487,92671],74) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case255 X hX) (case256 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case258 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[181,73,127,1783,19423,63487],65) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case244 X hX) (case257 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case259 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74168,[181,1783,19423,63487,74167],68) R :=
  (tree_rules X hX).1 5 (74168,[181,1783,19423,63487,74167],68) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case260 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,73,127,1783,19423,63487],65) R :=
  (tree_rules X hX).2 _ _ _ (74167,9271,3) (by rfl) (case258 X hX) (case259 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case261 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).2 _ _ _ (63487,31,11) (by rfl) (case223 X hX) (case260 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case262 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[73,127,1783,19423,44887],57) R :=
  (tree_rules X hX).1 7 (44888,[73,127,1783,19423,44887],57) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case263 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,31,73,127,1783,19423],54) R :=
  (tree_rules X hX).2 _ _ _ (44887,5611,3) (by rfl) (case261 X hX) (case262 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case264 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18542,[181,31,73,127,607,1783],49) R :=
  (tree_rules X hX).2 _ _ _ (19423,607,5) (by rfl) (case54 X hX) (case263 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case265 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,31,607,1783,18541],50) R :=
  (tree_rules X hX).1 4 (92672,[181,31,607,1783,18541],50) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case266 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,607,1783,18541,92671],59) R :=
  (tree_rules X hX).1 3 (131072,[31,607,1783,18541,92671],59) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case267 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,607,1783,18541,92671,131071],76) R :=
  (tree_rules X hX).1 3 (228224,[31,607,1783,18541,92671,131071],76) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case268 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[31,607,18541,92671,131071,228223],83) R :=
  (tree_rules X hX).1 3 (253952,[31,607,18541,92671,131071,228223],83) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case269 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[607,18541,92671,131071,228223,253951],96) R :=
  (tree_rules X hX).1 6 (507902,[607,18541,92671,131071,228223,253951],96) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case270 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[607,18541,92671,131071,228223,507901],97) R :=
  (tree_rules X hX).1 1 (524288,[607,18541,92671,131071,228223,507901],97) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case271 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2373248,[607,18541,92671,131071,228223,507901,524287],116) R :=
  (tree_rules X hX).1 6 (2373248,[607,18541,92671,131071,228223,507901,524287],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case272 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[607,92671,131071,228223,507901,524287,2373247],123) R :=
  (tree_rules X hX).1 5 (4194272,[607,92671,131071,228223,507901,524287,2373247],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case273 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[607,92671,228223,507901,524287,2373247,4194271],128) R :=
  (tree_rules X hX).1 9 (4194272,[607,92671,228223,507901,524287,2373247,4194271],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case274 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[607,92671,131071,228223,507901,524287,2373247],123) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case272 X hX) (case273 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case275 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[607,131071,228223,507901,524287,2373247,2965471],128) R :=
  (tree_rules X hX).1 7 (2965472,[607,131071,228223,507901,524287,2373247,2965471],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case276 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2373248,[607,92671,131071,228223,507901,524287,2373247],123) R :=
  (tree_rules X hX).2 _ _ _ (2965471,92671,5) (by rfl) (case274 X hX) (case275 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case277 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[607,18541,92671,131071,228223,507901,524287],116) R :=
  (tree_rules X hX).2 _ _ _ (2373247,18541,7) (by rfl) (case271 X hX) (case276 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case278 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[607,18541,92671,131071,228223,507901],97) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case270 X hX) (case277 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case279 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[607,18541,92671,131071,228223,253951],96) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case269 X hX) (case278 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case280 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[31,607,18541,92671,131071,228223],83) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case268 X hX) (case279 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case281 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[31,607,1783,18541,92671,131071],76) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case267 X hX) (case280 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case282 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[31,607,1783,18541,92671],59) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case266 X hX) (case281 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case283 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,31,607,1783,18541],50) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case265 X hX) (case282 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case284 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,607,1783,18541,63487],61) R :=
  (tree_rules X hX).1 10 (92672,[181,607,1783,18541,63487],61) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case285 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[607,1783,18541,63487,92671],70) R :=
  (tree_rules X hX).1 5 (92672,[607,1783,18541,63487,92671],70) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case286 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,607,1783,18541,63487],61) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case284 X hX) (case285 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case287 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[181,31,607,1783,18541],50) R :=
  (tree_rules X hX).2 _ _ _ (63487,31,11) (by rfl) (case283 X hX) (case286 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case288 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[607,1783,18541,44887],53) R :=
  (tree_rules X hX).1 5 (44888,[607,1783,18541,44887],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case289 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37634,[181,31,607,1783,18541],50) R :=
  (tree_rules X hX).2 _ _ _ (44887,5611,3) (by rfl) (case287 X hX) (case288 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case290 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37634,[181,1783,18541,37633],51) R :=
  (tree_rules X hX).1 7 (37634,[181,1783,18541,37633],51) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case291 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18542,[181,31,607,1783,18541],50) R :=
  (tree_rules X hX).2 _ _ _ (37633,18817,1) (by rfl) (case289 X hX) (case290 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case292 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[181,31,73,127,607,1783],49) R :=
  (tree_rules X hX).2 _ _ _ (18541,9271,1) (by rfl) (case264 X hX) (case291 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case293 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[181,31,73,127,223,607],46) R :=
  (tree_rules X hX).2 _ _ _ (1783,223,3) (by rfl) (case33 X hX) (case292 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case294 : ∀ a, 64 ≤ a → ∀ R, ¬X a (224,[19,181,31,73,127,223],41) R :=
  (tree_rules X hX).2 _ _ _ (607,19,5) (by rfl) (case18 X hX) (case293 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case295 : ∀ a, 64 ≤ a → ∀ R, ¬X a (152,[19,181,7,31,73,127],36) R :=
  (tree_rules X hX).2 _ _ _ (223,7,5) (by rfl) (case5 X hX) (case294 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case296 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9344,[181,7,31,73,127,151],39) R :=
  (tree_rules X hX).1 7 (9344,[181,7,31,73,127,151],39) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case297 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37448,[181,7,31,127,151,9343],46) R :=
  (tree_rules X hX).1 10 (37448,[181,7,31,127,151,9343],46) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case298 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37448,[181,7,127,9343,37447],49) R :=
  (tree_rules X hX).1 7 (37448,[181,7,127,9343,37447],49) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case299 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28448,[181,7,31,127,151,9343],46) R :=
  (tree_rules X hX).2 _ _ _ (37447,4681,3) (by rfl) (case297 X hX) (case298 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case300 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,31,151,9343,28447],51) R :=
  (tree_rules X hX).1 9 (63488,[181,31,151,9343,28447],51) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case301 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,151,9343,28447,63487],62) R :=
  (tree_rules X hX).1 5 (131072,[181,151,9343,28447,63487],62) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case302 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,151,9343,28447,63487,131071],79) R :=
  (tree_rules X hX).1 10 (131072,[181,151,9343,28447,63487,131071],79) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case303 : ∀ a, 64 ≤ a → ∀ R, ¬X a (63488,[181,151,9343,28447,63487],62) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case301 X hX) (case302 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case304 : ∀ a, 64 ≤ a → ∀ R, ¬X a (56894,[181,31,151,9343,28447],51) R :=
  (tree_rules X hX).2 _ _ _ (63487,31,11) (by rfl) (case300 X hX) (case303 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case305 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,31,151,9343,56893],52) R :=
  (tree_rules X hX).1 7 (253952,[181,31,151,9343,56893],52) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case306 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,151,9343,56893,253951],65) R :=
  (tree_rules X hX).1 1 (524288,[181,151,9343,56893,253951],65) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case307 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[181,151,9343,56893,253951,524287],84) R :=
  (tree_rules X hX).1 7 (8126432,[181,151,9343,56893,253951,524287],84) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case308 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[181,151,9343,56893,524287,8126431],89) R :=
  (tree_rules X hX).1 9 (8126432,[181,151,9343,56893,524287,8126431],89) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case309 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[181,151,9343,56893,253951,524287],84) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case307 X hX) (case308 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case310 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,151,9343,56893,253951],65) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case306 X hX) (case309 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case311 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[181,151,9343,56893,507901],66) R :=
  (tree_rules X hX).1 3 (507902,[181,151,9343,56893,507901],66) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case312 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[181,151,9343,56893,253951],65) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case310 X hX) (case311 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case313 : ∀ a, 64 ≤ a → ∀ R, ¬X a (56894,[181,31,151,9343,56893],52) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case305 X hX) (case312 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case314 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[181,31,151,9343,28447],51) R :=
  (tree_rules X hX).2 _ _ _ (56893,28447,1) (by rfl) (case304 X hX) (case313 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case315 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44888,[151,9343,28447,44887],54) R :=
  (tree_rules X hX).1 1 (44888,[151,9343,28447,44887],54) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case316 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28448,[181,31,151,9343,28447],51) R :=
  (tree_rules X hX).2 _ _ _ (44887,5611,3) (by rfl) (case314 X hX) (case315 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case317 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[181,7,31,127,151,9343],46) R :=
  (tree_rules X hX).2 _ _ _ (28447,889,5) (by rfl) (case299 X hX) (case316 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case318 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149792,[7,31,127,151,9343,23167],53) R :=
  (tree_rules X hX).1 9 (149792,[7,31,127,151,9343,23167],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case319 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149792,[7,127,9343,23167,149791],58) R :=
  (tree_rules X hX).1 6 (149792,[7,127,9343,23167,149791],58) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case320 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,31,127,151,9343,23167],53) R :=
  (tree_rules X hX).2 _ _ _ (149791,4681,5) (by rfl) (case318 X hX) (case319 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case321 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).1 7 (523208,[7,31,127,151,9343,23167,131071],70) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case322 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[31,127,151,23167,131071,523207],73) R :=
  (tree_rules X hX).1 6 (523208,[31,127,151,23167,131071,523207],73) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case323 : ∀ a, 64 ≤ a → ∀ R, ¬X a (455168,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).2 _ _ _ (523207,65401,3) (by rfl) (case321 X hX) (case322 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case324 : ∀ a, 64 ≤ a → ∀ R, ¬X a (455168,[31,151,9343,23167,131071,455167],79) R :=
  (tree_rules X hX).1 4 (455168,[31,151,9343,23167,131071,455167],79) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case325 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).2 _ _ _ (455167,889,9) (by rfl) (case323 X hX) (case324 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case326 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,127,151,9343,23167,131071,253951],83) R :=
  (tree_rules X hX).1 5 (524288,[7,127,151,9343,23167,131071,253951],83) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case327 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[7,127,151,9343,23167,131071,253951,524287],102) R :=
  (tree_rules X hX).1 4 (1048574,[7,127,151,9343,23167,131071,253951,524287],102) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case328 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1820672,[7,127,151,9343,23167,131071,253951,1048573],103) R :=
  (tree_rules X hX).1 4 (1820672,[7,127,151,9343,23167,131071,253951,1048573],103) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case329 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1820672,[151,9343,23167,131071,253951,1048573,1820671],114) R :=
  (tree_rules X hX).1 9 (1820672,[151,9343,23167,131071,253951,1048573,1820671],114) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case330 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073912,[7,127,151,9343,23167,131071,253951,1048573],103) R :=
  (tree_rules X hX).2 _ _ _ (1820671,889,11) (by rfl) (case328 X hX) (case329 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case331 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073912,[9343,23167,131071,253951,1048573,1073911],106) R :=
  (tree_rules X hX).1 4 (1073912,[9343,23167,131071,253951,1048573,1073911],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case332 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[7,127,151,9343,23167,131071,253951,1048573],103) R :=
  (tree_rules X hX).2 _ _ _ (1073911,134239,3) (by rfl) (case330 X hX) (case331 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case333 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[7,127,151,9343,23167,131071,253951,524287],102) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case327 X hX) (case332 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case334 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[127,151,9343,23167,131071,253951,524287,917503],119) R :=
  (tree_rules X hX).1 7 (917504,[127,151,9343,23167,131071,253951,524287,917503],119) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case335 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[7,127,151,9343,23167,131071,253951,524287],102) R :=
  (tree_rules X hX).2 _ _ _ (917503,7,17) (by rfl) (case333 X hX) (case334 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case336 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[7,127,151,9343,131071,253951,524287,741343],107) R :=
  (tree_rules X hX).1 5 (4194272,[7,127,151,9343,131071,253951,524287,741343],107) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case337 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[7,127,151,9343,253951,524287,741343,4194271],112) R :=
  (tree_rules X hX).1 4 (8126432,[7,127,151,9343,253951,524287,741343,4194271],112) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case338 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[7,127,151,9343,524287,741343,4194271,8126431],117) R :=
  (tree_rules X hX).1 6 (8126432,[7,127,151,9343,524287,741343,4194271,8126431],117) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case339 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[7,127,151,9343,253951,524287,741343,4194271],112) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case337 X hX) (case338 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case340 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[7,127,151,9343,131071,253951,524287,741343],107) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case336 X hX) (case339 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case341 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[127,151,9343,253951,524287,741343,1834993],108) R :=
  (tree_rules X hX).1 7 (1834994,[127,151,9343,253951,524287,741343,1834993],108) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case342 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1820672,[7,127,151,9343,131071,253951,524287,741343],107) R :=
  (tree_rules X hX).2 _ _ _ (1834993,917497,1) (by rfl) (case340 X hX) (case341 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case343 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[151,9343,131071,253951,524287,741343,1820671],118) R :=
  (tree_rules X hX).1 4 (11286344,[151,9343,131071,253951,524287,741343,1820671],118) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case344 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14565368,[131071,253951,524287,741343,1820671,11286343],121) R :=
  (tree_rules X hX).1 8 (14565368,[131071,253951,524287,741343,1820671,11286343],121) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case345 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14565368,[131071,253951,524287,741343,11286343,14565367],124) R :=
  (tree_rules X hX).1 6 (14565368,[131071,253951,524287,741343,11286343,14565367],124) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case346 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[131071,253951,524287,741343,1820671,11286343],121) R :=
  (tree_rules X hX).2 _ _ _ (14565367,1820671,3) (by rfl) (case344 X hX) (case345 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case347 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[151,9343,131071,253951,524287,741343,1820671],118) R :=
  (tree_rules X hX).2 _ _ _ (11286343,1410793,3) (by rfl) (case343 X hX) (case346 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case348 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[151,9343,131071,524287,741343,1820671,8126431],123) R :=
  (tree_rules X hX).1 2 (16777184,[151,9343,131071,524287,741343,1820671,8126431],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case349 : ∀ a, 64 ≤ a → ∀ R, ¬X a (58261472,[151,9343,131071,741343,1820671,8126431,16777183],128) R :=
  (tree_rules X hX).1 6 (58261472,[151,9343,131071,741343,1820671,8126431,16777183],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case350 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[151,9343,131071,741343,8126431,16777183,58261471],133) R :=
  (tree_rules X hX).1 8 (65011448,[151,9343,131071,741343,8126431,16777183,58261471],133) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case351 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[151,9343,131071,741343,16777183,58261471,65011447],136) R :=
  (tree_rules X hX).1 9 (65011448,[151,9343,131071,741343,16777183,58261471,65011447],136) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case352 : ∀ a, 64 ≤ a → ∀ R, ¬X a (58261472,[151,9343,131071,741343,8126431,16777183,58261471],133) R :=
  (tree_rules X hX).2 _ _ _ (65011447,8126431,3) (by rfl) (case350 X hX) (case351 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case353 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[151,9343,131071,741343,1820671,8126431,16777183],128) R :=
  (tree_rules X hX).2 _ _ _ (58261471,1820671,5) (by rfl) (case349 X hX) (case352 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case354 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16252862,[151,9343,131071,524287,741343,1820671,8126431],123) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case348 X hX) (case353 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case355 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16252862,[151,9343,131071,524287,741343,1820671,16252861],124) R :=
  (tree_rules X hX).1 6 (16252862,[151,9343,131071,524287,741343,1820671,16252861],124) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case356 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14565368,[151,9343,131071,524287,741343,1820671,8126431],123) R :=
  (tree_rules X hX).2 _ _ _ (16252861,8126431,1) (by rfl) (case354 X hX) (case355 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case357 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14565368,[151,9343,131071,524287,741343,8126431,14565367],126) R :=
  (tree_rules X hX).1 7 (14565368,[151,9343,131071,524287,741343,8126431,14565367],126) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case358 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[151,9343,131071,524287,741343,1820671,8126431],123) R :=
  (tree_rules X hX).2 _ _ _ (14565367,1820671,3) (by rfl) (case356 X hX) (case357 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case359 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[131071,524287,741343,1820671,8126431,11286343],126) R :=
  (tree_rules X hX).1 7 (11286344,[131071,524287,741343,1820671,8126431,11286343],126) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case360 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[151,9343,131071,524287,741343,1820671,8126431],123) R :=
  (tree_rules X hX).2 _ _ _ (11286343,1410793,3) (by rfl) (case358 X hX) (case359 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case361 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1820672,[151,9343,131071,253951,524287,741343,1820671],118) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case347 X hX) (case360 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case362 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[7,127,151,9343,131071,253951,524287,741343],107) R :=
  (tree_rules X hX).2 _ _ _ (1820671,889,11) (by rfl) (case342 X hX) (case361 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case363 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,127,151,9343,23167,131071,253951,524287],102) R :=
  (tree_rules X hX).2 _ _ _ (741343,23167,5) (by rfl) (case335 X hX) (case362 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case364 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[7,127,151,9343,23167,131071,253951],83) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case326 X hX) (case363 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case365 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,151,23167,131071,253951,523207],86) R :=
  (tree_rules X hX).1 3 (524288,[127,151,23167,131071,253951,523207],86) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case366 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,151,23167,131071,253951,523207,524287],105) R :=
  (tree_rules X hX).1 3 (8126432,[127,151,23167,131071,253951,523207,524287],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case367 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[127,151,23167,131071,523207,524287,8126431],110) R :=
  (tree_rules X hX).1 10 (8126432,[127,151,23167,131071,523207,524287,8126431],110) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case368 : ∀ a, 64 ≤ a → ∀ R, ¬X a (6996434,[127,151,23167,131071,253951,523207,524287],105) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case366 X hX) (case367 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case369 : ∀ a, 64 ≤ a → ∀ R, ¬X a (6996434,[127,131071,253951,523207,524287,6996433],106) R :=
  (tree_rules X hX).1 4 (6996434,[127,131071,253951,523207,524287,6996433],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case370 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,151,23167,131071,253951,523207,524287],105) R :=
  (tree_rules X hX).2 _ _ _ (6996433,3498217,1) (by rfl) (case368 X hX) (case369 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case371 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[127,151,23167,131071,253951,523207],86) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case365 X hX) (case370 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case372 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[7,127,151,9343,23167,131071,253951],83) R :=
  (tree_rules X hX).2 _ _ _ (523207,65401,3) (by rfl) (case364 X hX) (case371 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case373 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[7,127,151,9343,23167,131071,507901],84) R :=
  (tree_rules X hX).1 4 (741344,[7,127,151,9343,23167,131071,507901],84) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case374 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[7,127,151,9343,131071,507901,741343],89) R :=
  (tree_rules X hX).1 11 (741344,[7,127,151,9343,131071,507901,741343],89) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case375 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,127,151,9343,23167,131071,507901],84) R :=
  (tree_rules X hX).2 _ _ _ (741343,23167,5) (by rfl) (case373 X hX) (case374 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case376 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14680064,[7,127,151,9343,23167,131071,507901,524287],103) R :=
  (tree_rules X hX).1 8 (14680064,[7,127,151,9343,23167,131071,507901,524287],103) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case377 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14680064,[127,151,9343,23167,131071,507901,524287,14680063],124) R :=
  (tree_rules X hX).1 8 (14680064,[127,151,9343,23167,131071,507901,524287,14680063],124) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case378 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[7,127,151,9343,23167,131071,507901,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (14680063,7,21) (by rfl) (case376 X hX) (case377 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case379 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[7,127,23167,131071,507901,524287,11286343],106) R :=
  (tree_rules X hX).1 6 (16777184,[7,127,23167,131071,507901,524287,11286343],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case380 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[7,127,23167,131071,507901,11286343,16777183],111) R :=
  (tree_rules X hX).1 5 (67108352,[7,127,23167,131071,507901,11286343,16777183],111) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case381 : ∀ a, 64 ≤ a → ∀ R, ¬X a (536866808,[7,127,23167,507901,11286343,16777183,67108351],120) R :=
  (tree_rules X hX).1 4 (536866808,[7,127,23167,507901,11286343,16777183,67108351],120) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case382 : ∀ a, 64 ≤ a → ∀ R, ¬X a (939522248,[7,127,23167,507901,11286343,16777183,536866807],123) R :=
  (tree_rules X hX).1 7 (939522248,[7,127,23167,507901,11286343,16777183,536866807],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case383 : ∀ a, 64 ≤ a → ∀ R, ¬X a (939522248,[127,23167,507901,11286343,536866807,939522247],126) R :=
  (tree_rules X hX).1 6 (939522248,[127,23167,507901,11286343,536866807,939522247],126) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case384 : ∀ a, 64 ≤ a → ∀ R, ¬X a (536866808,[7,127,23167,507901,11286343,16777183,536866807],123) R :=
  (tree_rules X hX).2 _ _ _ (939522247,117440281,3) (by rfl) (case382 X hX) (case383 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case385 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[7,127,23167,507901,11286343,16777183,67108351],120) R :=
  (tree_rules X hX).2 _ _ _ (536866807,67108351,3) (by rfl) (case381 X hX) (case384 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case386 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[7,127,23167,131071,507901,11286343,16777183],111) R :=
  (tree_rules X hX).2 _ _ _ (67108351,131071,9) (by rfl) (case380 X hX) (case385 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case387 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14680064,[7,127,23167,131071,507901,524287,11286343],106) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case379 X hX) (case386 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case388 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14680064,[127,23167,131071,507901,524287,11286343,14680063],127) R :=
  (tree_rules X hX).1 3 (14680064,[127,23167,131071,507901,524287,11286343,14680063],127) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case389 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[7,127,23167,131071,507901,524287,11286343],106) R :=
  (tree_rules X hX).2 _ _ _ (14680063,7,21) (by rfl) (case387 X hX) (case388 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case390 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8658944,[7,127,151,9343,23167,131071,507901,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (11286343,1410793,3) (by rfl) (case378 X hX) (case389 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case391 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8658944,[127,9343,23167,131071,507901,524287,8658943],116) R :=
  (tree_rules X hX).1 4 (8658944,[127,9343,23167,131071,507901,524287,8658943],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case392 : ∀ a, 64 ≤ a → ∀ R, ¬X a (6996434,[7,127,151,9343,23167,131071,507901,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (8658943,1057,13) (by rfl) (case390 X hX) (case391 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case393 : ∀ a, 64 ≤ a → ∀ R, ¬X a (6996434,[7,127,9343,131071,507901,524287,6996433],104) R :=
  (tree_rules X hX).1 6 (6996434,[7,127,9343,131071,507901,524287,6996433],104) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case394 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,127,151,9343,23167,131071,507901,524287],103) R :=
  (tree_rules X hX).2 _ _ _ (6996433,3498217,1) (by rfl) (case392 X hX) (case393 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case395 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[7,127,151,9343,23167,131071,507901],84) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case375 X hX) (case394 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case396 : ∀ a, 64 ≤ a → ∀ R, ¬X a (523208,[127,151,23167,131071,507901,523207],87) R :=
  (tree_rules X hX).1 4 (523208,[127,151,23167,131071,507901,523207],87) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case397 : ∀ a, 64 ≤ a → ∀ R, ¬X a (507902,[7,127,151,9343,23167,131071,507901],84) R :=
  (tree_rules X hX).2 _ _ _ (523207,65401,3) (by rfl) (case395 X hX) (case396 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case398 : ∀ a, 64 ≤ a → ∀ R, ¬X a (455168,[7,127,151,9343,23167,131071,253951],83) R :=
  (tree_rules X hX).2 _ _ _ (507901,253951,1) (by rfl) (case372 X hX) (case397 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case399 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[151,9343,23167,131071,253951,455167],92) R :=
  (tree_rules X hX).1 1 (741344,[151,9343,23167,131071,253951,455167],92) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case400 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[151,9343,131071,253951,455167,741343],97) R :=
  (tree_rules X hX).1 2 (4194272,[151,9343,131071,253951,455167,741343],97) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case401 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[151,9343,253951,455167,741343,4194271],102) R :=
  (tree_rules X hX).1 3 (8126432,[151,9343,253951,455167,741343,4194271],102) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case402 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[151,9343,455167,741343,4194271,8126431],107) R :=
  (tree_rules X hX).1 3 (11286344,[151,9343,455167,741343,4194271,8126431],107) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case403 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[455167,741343,4194271,8126431,11286343],110) R :=
  (tree_rules X hX).1 4 (33554168,[455167,741343,4194271,8126431,11286343],110) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case404 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[455167,741343,8126431,11286343,33554167],113) R :=
  (tree_rules X hX).1 8 (65011448,[455167,741343,8126431,11286343,33554167],113) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case405 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65011448,[455167,741343,11286343,33554167,65011447],116) R :=
  (tree_rules X hX).1 8 (65011448,[455167,741343,11286343,33554167,65011447],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case406 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[455167,741343,8126431,11286343,33554167],113) R :=
  (tree_rules X hX).2 _ _ _ (65011447,8126431,3) (by rfl) (case404 X hX) (case405 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case407 : ∀ a, 64 ≤ a → ∀ R, ¬X a (11286344,[455167,741343,4194271,8126431,11286343],110) R :=
  (tree_rules X hX).2 _ _ _ (33554167,4194271,3) (by rfl) (case403 X hX) (case406 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case408 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8126432,[151,9343,455167,741343,4194271,8126431],107) R :=
  (tree_rules X hX).2 _ _ _ (11286343,1410793,3) (by rfl) (case402 X hX) (case407 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case409 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[151,9343,253951,455167,741343,4194271],102) R :=
  (tree_rules X hX).2 _ _ _ (8126431,253951,5) (by rfl) (case401 X hX) (case408 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case410 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741344,[151,9343,131071,253951,455167,741343],97) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case400 X hX) (case409 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case411 : ∀ a, 64 ≤ a → ∀ R, ¬X a (455168,[151,9343,23167,131071,253951,455167],92) R :=
  (tree_rules X hX).2 _ _ _ (741343,23167,5) (by rfl) (case399 X hX) (case410 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case412 : ∀ a, 64 ≤ a → ∀ R, ¬X a (253952,[7,127,151,9343,23167,131071,253951],83) R :=
  (tree_rules X hX).2 _ _ _ (455167,889,9) (by rfl) (case398 X hX) (case411 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case413 : ∀ a, 64 ≤ a → ∀ R, ¬X a (220472,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).2 _ _ _ (253951,31,13) (by rfl) (case325 X hX) (case412 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case414 : ∀ a, 64 ≤ a → ∀ R, ¬X a (440942,[151,9343,23167,131071,220471],73) R :=
  (tree_rules X hX).1 10 (440942,[151,9343,23167,131071,220471],73) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case415 : ∀ a, 64 ≤ a → ∀ R, ¬X a (440942,[151,9343,23167,131071,440941],74) R :=
  (tree_rules X hX).1 3 (440942,[151,9343,23167,131071,440941],74) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case416 : ∀ a, 64 ≤ a → ∀ R, ¬X a (220472,[151,9343,23167,131071,220471],73) R :=
  (tree_rules X hX).2 _ _ _ (440941,220471,1) (by rfl) (case414 X hX) (case415 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case417 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149792,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).2 _ _ _ (220471,27559,3) (by rfl) (case413 X hX) (case416 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case418 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149792,[7,127,9343,23167,131071,149791],75) R :=
  (tree_rules X hX).1 4 (149792,[7,127,9343,23167,131071,149791],75) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case419 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,31,127,151,9343,23167,131071],70) R :=
  (tree_rules X hX).2 _ _ _ (149791,4681,5) (by rfl) (case417 X hX) (case418 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case420 : ∀ a, 64 ≤ a → ∀ R, ¬X a (111104,[7,31,127,151,9343,23167],53) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case320 X hX) (case419 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case421 : ∀ a, 64 ≤ a → ∀ R, ¬X a (111104,[127,151,9343,23167,111103],62) R :=
  (tree_rules X hX).1 3 (111104,[127,151,9343,23167,111103],62) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case422 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[7,31,127,151,9343,23167],53) R :=
  (tree_rules X hX).2 _ _ _ (111103,217,9) (by rfl) (case420 X hX) (case421 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case423 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9344,[181,7,31,127,151,9343],46) R :=
  (tree_rules X hX).2 _ _ _ (23167,181,7) (by rfl) (case317 X hX) (case422 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case424 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7874,[181,7,31,73,127,151],39) R :=
  (tree_rules X hX).2 _ _ _ (9343,73,7) (by rfl) (case296 X hX) (case423 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case425 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65408,[181,7,73,151,7873],40) R :=
  (tree_rules X hX).1 8 (65408,[181,7,73,151,7873],40) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case426 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65408,[181,151,7873,65407],47) R :=
  (tree_rules X hX).1 5 (65408,[181,151,7873,65407],47) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case427 : ∀ a, 64 ≤ a → ∀ R, ¬X a (62984,[181,7,73,151,7873],40) R :=
  (tree_rules X hX).2 _ _ _ (65407,511,7) (by rfl) (case425 X hX) (case426 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case428 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,7,73,151,62983],43) R :=
  (tree_rules X hX).1 3 (131072,[181,7,73,151,62983],43) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case429 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,7,73,151,62983,131071],60) R :=
  (tree_rules X hX).1 9 (149504,[181,7,73,151,62983,131071],60) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case430 : ∀ a, 64 ≤ a → ∀ R, ¬X a (149504,[181,7,151,62983,131071,149503],71) R :=
  (tree_rules X hX).1 8 (149504,[181,7,151,62983,131071,149503],71) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case431 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,7,73,151,62983,131071],60) R :=
  (tree_rules X hX).2 _ _ _ (149503,73,11) (by rfl) (case429 X hX) (case430 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case432 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,7,73,151,62983],43) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case428 X hX) (case431 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case433 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,73,151,62983,92671],52) R :=
  (tree_rules X hX).1 7 (131072,[7,73,151,62983,92671],52) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case434 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,73,151,62983,92671,131071],69) R :=
  (tree_rules X hX).1 4 (524288,[7,73,151,62983,92671,131071],69) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case435 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[7,73,151,62983,92671,131071,524287],88) R :=
  (tree_rules X hX).1 8 (917504,[7,73,151,62983,92671,131071,524287],88) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case436 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[73,151,62983,92671,131071,524287,917503],105) R :=
  (tree_rules X hX).1 7 (917504,[73,151,62983,92671,131071,524287,917503],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case437 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,73,151,62983,92671,131071,524287],88) R :=
  (tree_rules X hX).2 _ _ _ (917503,7,17) (by rfl) (case435 X hX) (case436 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case438 : ∀ a, 64 ≤ a → ∀ R, ¬X a (261632,[7,73,151,62983,92671,131071],69) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case434 X hX) (case437 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case439 : ∀ a, 64 ≤ a → ∀ R, ¬X a (261632,[151,62983,92671,131071,261631],78) R :=
  (tree_rules X hX).1 4 (261632,[151,62983,92671,131071,261631],78) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case440 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,73,151,62983,92671,131071],69) R :=
  (tree_rules X hX).2 _ _ _ (261631,511,9) (by rfl) (case438 X hX) (case439 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case441 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[7,73,151,62983,92671],52) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case433 X hX) (case440 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case442 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65408,[181,7,73,151,62983],43) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case432 X hX) (case441 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case443 : ∀ a, 64 ≤ a → ∀ R, ¬X a (65408,[181,151,62983,65407],50) R :=
  (tree_rules X hX).1 5 (65408,[181,151,62983,65407],50) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case444 : ∀ a, 64 ≤ a → ∀ R, ¬X a (62984,[181,7,73,151,62983],43) R :=
  (tree_rules X hX).2 _ _ _ (65407,511,7) (by rfl) (case442 X hX) (case443 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case445 : ∀ a, 64 ≤ a → ∀ R, ¬X a (40544,[181,7,73,151,7873],40) R :=
  (tree_rules X hX).2 _ _ _ (62983,7873,3) (by rfl) (case427 X hX) (case444 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case446 : ∀ a, 64 ≤ a → ∀ R, ¬X a (40544,[73,151,7873,40543],45) R :=
  (tree_rules X hX).1 5 (40544,[73,151,7873,40543],45) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case447 : ∀ a, 64 ≤ a → ∀ R, ¬X a (7874,[181,7,73,151,7873],40) R :=
  (tree_rules X hX).2 _ _ _ (40543,1267,5) (by rfl) (case445 X hX) (case446 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case448 : ∀ a, 64 ≤ a → ∀ R, ¬X a (152,[181,7,31,73,127,151],39) R :=
  (tree_rules X hX).2 _ _ _ (7873,3937,1) (by rfl) (case424 X hX) (case447 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case449 : ∀ a, 64 ≤ a → ∀ R, ¬X a (128,[19,181,7,31,73,127],36) R :=
  (tree_rules X hX).2 _ _ _ (151,19,3) (by rfl) (case295 X hX) (case448 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case450 : ∀ a, 64 ≤ a → ∀ R, ¬X a (74,[19,181,7,31,73],29) R :=
  (tree_rules X hX).2 _ _ _ (127,1,7) (by rfl) (case4 X hX) (case449 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case451 : ∀ a, 64 ≤ a → ∀ R, ¬X a (62,[19,181,7,31,37],28) R :=
  (tree_rules X hX).2 _ _ _ (73,37,1) (by rfl) (case3 X hX) (case450 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case452 : ∀ a, 64 ≤ a → ∀ R, ¬X a (152,[19,181,7,37,61],29) R :=
  (tree_rules X hX).1 5 (152,[19,181,7,37,61],29) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case453 : ∀ a, 64 ≤ a → ∀ R, ¬X a (224,[181,7,37,61,151],32) R :=
  (tree_rules X hX).1 3 (224,[181,7,37,61,151],32) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case454 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1952,[181,37,61,151,223],37) R :=
  (tree_rules X hX).1 5 (1952,[181,37,61,151,223],37) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case455 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4832,[181,37,151,223,1951],42) R :=
  (tree_rules X hX).1 6 (4832,[181,37,151,223,1951],42) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case456 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9662,[181,37,223,1951,4831],47) R :=
  (tree_rules X hX).1 3 (9662,[181,37,223,1951,4831],47) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case457 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9662,[181,37,223,1951,9661],48) R :=
  (tree_rules X hX).1 9 (9662,[181,37,223,1951,9661],48) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case458 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4832,[181,37,223,1951,4831],47) R :=
  (tree_rules X hX).2 _ _ _ (9661,4831,1) (by rfl) (case456 X hX) (case457 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case459 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1952,[181,37,151,223,1951],42) R :=
  (tree_rules X hX).2 _ _ _ (4831,151,5) (by rfl) (case455 X hX) (case458 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case460 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[181,37,61,151,223],37) R :=
  (tree_rules X hX).2 _ _ _ (1951,61,5) (by rfl) (case454 X hX) (case459 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case461 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4832,[181,37,61,151,1783],40) R :=
  (tree_rules X hX).1 7 (4832,[181,37,61,151,1783],40) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case462 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9662,[181,37,61,1783,4831],45) R :=
  (tree_rules X hX).1 7 (9662,[181,37,61,1783,4831],45) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case463 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,37,61,1783,9661],46) R :=
  (tree_rules X hX).1 7 (228224,[181,37,61,1783,9661],46) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case464 : ∀ a, 64 ≤ a → ∀ R, ¬X a (228224,[181,37,61,9661,228223],53) R :=
  (tree_rules X hX).1 8 (228224,[181,37,61,9661,228223],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case465 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131942,[181,37,61,1783,9661],46) R :=
  (tree_rules X hX).2 _ _ _ (228223,1783,7) (by rfl) (case463 X hX) (case464 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case466 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131942,[181,61,9661,131941],47) R :=
  (tree_rules X hX).1 3 (131942,[181,61,9661,131941],47) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case467 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,37,61,1783,9661],46) R :=
  (tree_rules X hX).2 _ _ _ (131941,65971,1) (by rfl) (case465 X hX) (case466 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case468 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,37,61,1783,9661,131071],63) R :=
  (tree_rules X hX).1 7 (131072,[181,37,61,1783,9661,131071],63) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case469 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9662,[181,37,61,1783,9661],46) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case467 X hX) (case468 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case470 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4832,[181,37,61,1783,4831],45) R :=
  (tree_rules X hX).2 _ _ _ (9661,4831,1) (by rfl) (case462 X hX) (case469 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case471 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4514,[181,37,61,151,1783],40) R :=
  (tree_rules X hX).2 _ _ _ (4831,151,5) (by rfl) (case461 X hX) (case470 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case472 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4514,[181,151,1783,4513],41) R :=
  (tree_rules X hX).1 2 (4514,[181,151,1783,4513],41) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case473 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1784,[181,37,61,151,1783],40) R :=
  (tree_rules X hX).2 _ _ _ (4513,2257,1) (by rfl) (case471 X hX) (case472 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case474 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[181,37,61,151,223],37) R :=
  (tree_rules X hX).2 _ _ _ (1783,223,3) (by rfl) (case460 X hX) (case473 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case475 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[37,61,151,223,1447],40) R :=
  (tree_rules X hX).1 2 (1448,[37,61,151,223,1447],40) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case476 : ∀ a, 64 ≤ a → ∀ R, ¬X a (224,[181,37,61,151,223],37) R :=
  (tree_rules X hX).2 _ _ _ (1447,181,3) (by rfl) (case474 X hX) (case475 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case477 : ∀ a, 64 ≤ a → ∀ R, ¬X a (152,[181,7,37,61,151],32) R :=
  (tree_rules X hX).2 _ _ _ (223,7,5) (by rfl) (case453 X hX) (case476 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case478 : ∀ a, 64 ≤ a → ∀ R, ¬X a (128,[19,181,7,37,61],29) R :=
  (tree_rules X hX).2 _ _ _ (151,19,3) (by rfl) (case452 X hX) (case477 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case479 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[19,181,7,37,61,127],36) R :=
  (tree_rules X hX).1 4 (608,[19,181,7,37,61,127],36) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case480 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1214,[181,7,37,61,127,607],41) R :=
  (tree_rules X hX).1 5 (1214,[181,7,37,61,127,607],41) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case481 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[181,7,37,61,127,1213],42) R :=
  (tree_rules X hX).1 4 (1448,[181,7,37,61,127,1213],42) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case482 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1448,[7,37,61,127,1213,1447],45) R :=
  (tree_rules X hX).1 10 (1448,[7,37,61,127,1213,1447],45) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case483 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1214,[181,7,37,61,127,1213],42) R :=
  (tree_rules X hX).2 _ _ _ (1447,181,3) (by rfl) (case481 X hX) (case482 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case484 : ∀ a, 64 ≤ a → ∀ R, ¬X a (854,[181,7,37,61,127,607],41) R :=
  (tree_rules X hX).2 _ _ _ (1213,607,1) (by rfl) (case480 X hX) (case483 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case485 : ∀ a, 64 ≤ a → ∀ R, ¬X a (854,[181,37,127,607,853],42) R :=
  (tree_rules X hX).1 9 (854,[181,37,127,607,853],42) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case486 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[181,7,37,61,127,607],41) R :=
  (tree_rules X hX).2 _ _ _ (853,427,1) (by rfl) (case484 X hX) (case485 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case487 : ∀ a, 64 ≤ a → ∀ R, ¬X a (488,[19,181,7,37,61,127],36) R :=
  (tree_rules X hX).2 _ _ _ (607,19,5) (by rfl) (case479 X hX) (case486 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case488 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[19,181,7,37,127,487],39) R :=
  (tree_rules X hX).1 4 (608,[19,181,7,37,127,487],39) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case489 : ∀ a, 64 ≤ a → ∀ R, ¬X a (5792,[181,7,37,127,487,607],44) R :=
  (tree_rules X hX).1 7 (5792,[181,7,37,127,487,607],44) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case490 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[7,37,127,487,607,5791],49) R :=
  (tree_rules X hX).1 6 (15584,[7,37,127,487,607,5791],49) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case491 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[7,37,127,607,5791,15583],54) R :=
  (tree_rules X hX).1 6 (15584,[7,37,127,607,5791,15583],54) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case492 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9398,[7,37,127,487,607,5791],49) R :=
  (tree_rules X hX).2 _ _ _ (15583,487,5) (by rfl) (case490 X hX) (case491 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case493 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18794,[7,487,607,5791,9397],50) R :=
  (tree_rules X hX).1 7 (18794,[7,487,607,5791,9397],50) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case494 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[7,487,607,5791,18793],51) R :=
  (tree_rules X hX).1 6 (19424,[7,487,607,5791,18793],51) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case495 : ∀ a, 64 ≤ a → ∀ R, ¬X a (46328,[7,487,5791,18793,19423],56) R :=
  (tree_rules X hX).1 4 (46328,[7,487,5791,18793,19423],56) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case496 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,487,18793,19423,46327],59) R :=
  (tree_rules X hX).1 7 (131072,[7,487,18793,19423,46327],59) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case497 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,487,18793,19423,46327,131071],76) R :=
  (tree_rules X hX).1 5 (131072,[7,487,18793,19423,46327,131071],76) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case498 : ∀ a, 64 ≤ a → ∀ R, ¬X a (46328,[7,487,18793,19423,46327],59) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case496 X hX) (case497 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case499 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[7,487,5791,18793,19423],56) R :=
  (tree_rules X hX).2 _ _ _ (46327,5791,3) (by rfl) (case495 X hX) (case498 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case500 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18794,[7,487,607,5791,18793],51) R :=
  (tree_rules X hX).2 _ _ _ (19423,607,5) (by rfl) (case494 X hX) (case499 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case501 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[7,487,607,5791,9397],50) R :=
  (tree_rules X hX).2 _ _ _ (18793,9397,1) (by rfl) (case493 X hX) (case500 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case502 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18794,[7,607,5791,9397,15583],55) R :=
  (tree_rules X hX).1 11 (18794,[7,607,5791,9397,15583],55) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case503 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,607,5791,15583,18793],56) R :=
  (tree_rules X hX).1 4 (131072,[7,607,5791,15583,18793],56) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case504 : ∀ a, 64 ≤ a → ∀ R, ¬X a (150344,[7,607,5791,15583,18793,131071],73) R :=
  (tree_rules X hX).1 4 (150344,[7,607,5791,15583,18793,131071],73) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case505 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,607,5791,15583,131071,150343],76) R :=
  (tree_rules X hX).1 9 (524288,[7,607,5791,15583,131071,150343],76) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case506 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1202744,[7,607,5791,15583,131071,150343,524287],95) R :=
  (tree_rules X hX).1 4 (1202744,[7,607,5791,15583,131071,150343,524287],95) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case507 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[7,607,5791,15583,131071,524287,1202743],98) R :=
  (tree_rules X hX).1 5 (1994624,[7,607,5791,15583,131071,524287,1202743],98) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case508 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9621944,[7,607,5791,131071,524287,1202743,1994623],105) R :=
  (tree_rules X hX).1 3 (9621944,[7,607,5791,131071,524287,1202743,1994623],105) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case509 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9621944,[7,607,5791,131071,524287,1994623,9621943],108) R :=
  (tree_rules X hX).1 8 (9621944,[7,607,5791,131071,524287,1994623,9621943],108) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case510 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8701952,[7,607,5791,131071,524287,1202743,1994623],105) R :=
  (tree_rules X hX).2 _ _ _ (9621943,1202743,3) (by rfl) (case508 X hX) (case509 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case511 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8701952,[5791,131071,524287,1202743,1994623,8701951],116) R :=
  (tree_rules X hX).1 7 (8701952,[5791,131071,524287,1202743,1994623,8701951],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case512 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[7,607,5791,131071,524287,1202743,1994623],105) R :=
  (tree_rules X hX).2 _ _ _ (8701951,4249,11) (by rfl) (case510 X hX) (case511 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case513 : ∀ a, 64 ≤ a → ∀ R, ¬X a (47439872,[7,607,5791,524287,1202743,1994623,4194271],110) R :=
  (tree_rules X hX).1 3 (47439872,[7,607,5791,524287,1202743,1994623,4194271],110) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case514 : ∀ a, 64 ≤ a → ∀ R, ¬X a (379518968,[7,607,524287,1202743,1994623,4194271,47439871],123) R :=
  (tree_rules X hX).1 6 (379518968,[7,607,524287,1202743,1994623,4194271,47439871],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case515 : ∀ a, 64 ≤ a → ∀ R, ¬X a (379518968,[7,607,524287,1202743,1994623,4194271,379518967],126) R :=
  (tree_rules X hX).1 9 (379518968,[7,607,524287,1202743,1994623,4194271,379518967],126) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case516 : ∀ a, 64 ≤ a → ∀ R, ¬X a (47439872,[7,607,524287,1202743,1994623,4194271,47439871],123) R :=
  (tree_rules X hX).2 _ _ _ (379518967,47439871,3) (by rfl) (case514 X hX) (case515 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case517 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[7,607,5791,524287,1202743,1994623,4194271],110) R :=
  (tree_rules X hX).2 _ _ _ (47439871,5791,13) (by rfl) (case513 X hX) (case516 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case518 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[7,607,5791,131071,524287,1202743,1994623],105) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case512 X hX) (case517 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case519 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[7,607,5791,15583,131071,524287,1202743],98) R :=
  (tree_rules X hX).2 _ _ _ (1994623,15583,7) (by rfl) (case507 X hX) (case518 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case520 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[607,5791,15583,524287,1202743,1834993],99) R :=
  (tree_rules X hX).1 3 (1834994,[607,5791,15583,524287,1202743,1834993],99) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case521 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1202744,[7,607,5791,15583,131071,524287,1202743],98) R :=
  (tree_rules X hX).2 _ _ _ (1834993,917497,1) (by rfl) (case519 X hX) (case520 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case522 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[7,607,5791,15583,131071,150343,524287],95) R :=
  (tree_rules X hX).2 _ _ _ (1202743,150343,3) (by rfl) (case506 X hX) (case521 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case523 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[7,607,5791,15583,131071,150343,1048573],96) R :=
  (tree_rules X hX).1 4 (1994624,[7,607,5791,15583,131071,150343,1048573],96) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case524 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8701952,[7,607,5791,131071,150343,1048573,1994623],103) R :=
  (tree_rules X hX).1 4 (8701952,[7,607,5791,131071,150343,1048573,1994623],103) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case525 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8701952,[5791,131071,150343,1048573,1994623,8701951],114) R :=
  (tree_rules X hX).1 9 (8701952,[5791,131071,150343,1048573,1994623,8701951],114) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case526 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8419208,[7,607,5791,131071,150343,1048573,1994623],103) R :=
  (tree_rules X hX).2 _ _ _ (8701951,4249,11) (by rfl) (case524 X hX) (case525 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case527 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[607,5791,131071,1048573,1994623,8419207],106) R :=
  (tree_rules X hX).1 2 (67108352,[607,5791,131071,1048573,1994623,8419207],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case528 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189759488,[607,5791,1048573,1994623,8419207,67108351],115) R :=
  (tree_rules X hX).1 8 (189759488,[607,5791,1048573,1994623,8419207,67108351],115) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case529 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189759488,[607,1048573,1994623,8419207,67108351,189759487],130) R :=
  (tree_rules X hX).1 6 (189759488,[607,1048573,1994623,8419207,67108351,189759487],130) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case530 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[607,5791,1048573,1994623,8419207,67108351],115) R :=
  (tree_rules X hX).2 _ _ _ (189759487,5791,15) (by rfl) (case528 X hX) (case529 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case531 : ∀ a, 64 ≤ a → ∀ R, ¬X a (47439872,[607,5791,131071,1048573,1994623,8419207],106) R :=
  (tree_rules X hX).2 _ _ _ (67108351,131071,9) (by rfl) (case527 X hX) (case530 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case532 : ∀ a, 64 ≤ a → ∀ R, ¬X a (47439872,[607,131071,1048573,1994623,8419207,47439871],119) R :=
  (tree_rules X hX).1 3 (47439872,[607,131071,1048573,1994623,8419207,47439871],119) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case533 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8419208,[607,5791,131071,1048573,1994623,8419207],106) R :=
  (tree_rules X hX).2 _ _ _ (47439871,5791,13) (by rfl) (case531 X hX) (case532 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case534 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[7,607,5791,131071,150343,1048573,1994623],103) R :=
  (tree_rules X hX).2 _ _ _ (8419207,1052401,3) (by rfl) (case526 X hX) (case533 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case535 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[7,607,5791,15583,131071,150343,1048573],96) R :=
  (tree_rules X hX).2 _ _ _ (1994623,15583,7) (by rfl) (case523 X hX) (case534 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case536 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1834994,[607,5791,15583,150343,1048573,1834993],97) R :=
  (tree_rules X hX).1 1 (1834994,[607,5791,15583,150343,1048573,1834993],97) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case537 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[7,607,5791,15583,131071,150343,1048573],96) R :=
  (tree_rules X hX).2 _ _ _ (1834993,917497,1) (by rfl) (case535 X hX) (case536 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case538 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[7,607,5791,15583,131071,150343,524287],95) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case522 X hX) (case537 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case539 : ∀ a, 64 ≤ a → ∀ R, ¬X a (917504,[607,5791,15583,131071,150343,524287,917503],112) R :=
  (tree_rules X hX).1 9 (917504,[607,5791,15583,131071,150343,524287,917503],112) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case540 : ∀ a, 64 ≤ a → ∀ R, ¬X a (872648,[7,607,5791,15583,131071,150343,524287],95) R :=
  (tree_rules X hX).2 _ _ _ (917503,7,17) (by rfl) (case538 X hX) (case539 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case541 : ∀ a, 64 ≤ a → ∀ R, ¬X a (872648,[607,5791,131071,150343,524287,872647],98) R :=
  (tree_rules X hX).1 3 (872648,[607,5791,131071,150343,524287,872647],98) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case542 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[7,607,5791,15583,131071,150343,524287],95) R :=
  (tree_rules X hX).2 _ _ _ (872647,109081,3) (by rfl) (case540 X hX) (case541 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case543 : ∀ a, 64 ≤ a → ∀ R, ¬X a (150344,[7,607,5791,15583,131071,150343],76) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case505 X hX) (case542 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case544 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[7,607,5791,15583,18793,131071],73) R :=
  (tree_rules X hX).2 _ _ _ (150343,18793,3) (by rfl) (case504 X hX) (case543 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case545 : ∀ a, 64 ≤ a → ∀ R, ¬X a (18794,[7,607,5791,15583,18793],56) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case503 X hX) (case544 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case546 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[7,607,5791,9397,15583],55) R :=
  (tree_rules X hX).2 _ _ _ (18793,9397,1) (by rfl) (case502 X hX) (case545 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case547 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9398,[7,487,607,5791,9397],50) R :=
  (tree_rules X hX).2 _ _ _ (15583,487,5) (by rfl) (case501 X hX) (case546 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case548 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8288,[7,37,127,487,607,5791],49) R :=
  (tree_rules X hX).2 _ _ _ (9397,4699,1) (by rfl) (case492 X hX) (case547 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case549 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8288,[127,487,607,5791,8287],54) R :=
  (tree_rules X hX).1 13 (8288,[127,487,607,5791,8287],54) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case550 : ∀ a, 64 ≤ a → ∀ R, ¬X a (5792,[7,37,127,487,607,5791],49) R :=
  (tree_rules X hX).2 _ _ _ (8287,259,5) (by rfl) (case548 X hX) (case549 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case551 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3584,[181,7,37,127,487,607],44) R :=
  (tree_rules X hX).2 _ _ _ (5791,181,5) (by rfl) (case489 X hX) (case550 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case552 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,37,127,487,607,3583],53) R :=
  (tree_rules X hX).1 7 (19424,[181,37,127,487,607,3583],53) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case553 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[181,37,127,487,3583,19423],58) R :=
  (tree_rules X hX).1 6 (28664,[181,37,127,487,3583,19423],58) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case554 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37592,[181,37,127,487,19423,28663],61) R :=
  (tree_rules X hX).1 2 (37592,[181,37,127,487,19423,28663],61) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case555 : ∀ a, 64 ≤ a → ∀ R, ¬X a (75182,[181,487,19423,28663,37591],64) R :=
  (tree_rules X hX).1 10 (75182,[181,487,19423,28663,37591],64) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case556 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,487,19423,28663,75181],65) R :=
  (tree_rules X hX).1 9 (131072,[181,487,19423,28663,75181],65) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case557 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,487,19423,28663,75181,131071],82) R :=
  (tree_rules X hX).1 9 (131072,[181,487,19423,28663,75181,131071],82) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case558 : ∀ a, 64 ≤ a → ∀ R, ¬X a (75182,[181,487,19423,28663,75181],65) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case556 X hX) (case557 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case559 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37592,[181,487,19423,28663,37591],64) R :=
  (tree_rules X hX).2 _ _ _ (75181,37591,1) (by rfl) (case555 X hX) (case558 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case560 : ∀ a, 64 ≤ a → ∀ R, ¬X a (36038,[181,37,127,487,19423,28663],61) R :=
  (tree_rules X hX).2 _ _ _ (37591,4699,3) (by rfl) (case554 X hX) (case559 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case561 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,127,19423,28663,36037],62) R :=
  (tree_rules X hX).1 9 (92672,[181,127,19423,28663,36037],62) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case562 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[127,19423,28663,36037,92671],71) R :=
  (tree_rules X hX).1 8 (92672,[127,19423,28663,36037,92671],71) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case563 : ∀ a, 64 ≤ a → ∀ R, ¬X a (72074,[181,127,19423,28663,36037],62) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case561 X hX) (case562 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case564 : ∀ a, 64 ≤ a → ∀ R, ¬X a (72074,[181,127,19423,28663,72073],63) R :=
  (tree_rules X hX).1 7 (72074,[181,127,19423,28663,72073],63) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case565 : ∀ a, 64 ≤ a → ∀ R, ¬X a (36038,[181,127,19423,28663,36037],62) R :=
  (tree_rules X hX).2 _ _ _ (72073,36037,1) (by rfl) (case563 X hX) (case564 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case566 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[181,37,127,487,19423,28663],61) R :=
  (tree_rules X hX).2 _ _ _ (36037,18019,1) (by rfl) (case560 X hX) (case565 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case567 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[181,37,127,487,3583,19423],58) R :=
  (tree_rules X hX).2 _ _ _ (28663,3583,3) (by rfl) (case553 X hX) (case566 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case568 : ∀ a, 64 ≤ a → ∀ R, ¬X a (36038,[37,127,487,3583,19423,23167],65) R :=
  (tree_rules X hX).1 10 (36038,[37,127,487,3583,19423,23167],65) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case569 : ∀ a, 64 ≤ a → ∀ R, ¬X a (36038,[127,3583,19423,23167,36037],66) R :=
  (tree_rules X hX).1 7 (36038,[127,3583,19423,23167,36037],66) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case570 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[37,127,487,3583,19423,23167],65) R :=
  (tree_rules X hX).2 _ _ _ (36037,18019,1) (by rfl) (case568 X hX) (case569 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case571 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[37,127,487,19423,23167,28663],68) R :=
  (tree_rules X hX).1 5 (28664,[37,127,487,19423,23167,28663],68) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case572 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[37,127,487,3583,19423,23167],65) R :=
  (tree_rules X hX).2 _ _ _ (28663,3583,3) (by rfl) (case570 X hX) (case571 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case573 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,37,127,487,3583,19423],58) R :=
  (tree_rules X hX).2 _ _ _ (23167,181,7) (by rfl) (case567 X hX) (case572 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case574 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[181,37,127,487,607,3583],53) R :=
  (tree_rules X hX).2 _ _ _ (19423,607,5) (by rfl) (case552 X hX) (case573 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case575 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[181,37,127,607,3583,15583],58) R :=
  (tree_rules X hX).1 5 (28664,[181,37,127,607,3583,15583],58) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case576 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44918,[181,37,127,607,15583,28663],61) R :=
  (tree_rules X hX).1 4 (44918,[181,37,127,607,15583,28663],61) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case577 : ∀ a, 64 ≤ a → ∀ R, ¬X a (89834,[181,127,15583,28663,44917],62) R :=
  (tree_rules X hX).1 11 (89834,[181,127,15583,28663,44917],62) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case578 : ∀ a, 64 ≤ a → ∀ R, ¬X a (89834,[181,127,15583,28663,89833],63) R :=
  (tree_rules X hX).1 5 (89834,[181,127,15583,28663,89833],63) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case579 : ∀ a, 64 ≤ a → ∀ R, ¬X a (44918,[181,127,15583,28663,44917],62) R :=
  (tree_rules X hX).2 _ _ _ (89833,44917,1) (by rfl) (case577 X hX) (case578 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case580 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37592,[181,37,127,607,15583,28663],61) R :=
  (tree_rules X hX).2 _ _ _ (44917,22459,1) (by rfl) (case576 X hX) (case579 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case581 : ∀ a, 64 ≤ a → ∀ R, ¬X a (37592,[181,607,15583,28663,37591],64) R :=
  (tree_rules X hX).1 5 (37592,[181,607,15583,28663,37591],64) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case582 : ∀ a, 64 ≤ a → ∀ R, ¬X a (28664,[181,37,127,607,15583,28663],61) R :=
  (tree_rules X hX).2 _ _ _ (37591,4699,3) (by rfl) (case580 X hX) (case581 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case583 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[181,37,127,607,3583,15583],58) R :=
  (tree_rules X hX).2 _ _ _ (28663,3583,3) (by rfl) (case575 X hX) (case582 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case584 : ∀ a, 64 ≤ a → ∀ R, ¬X a (23168,[37,127,607,3583,15583,23167],65) R :=
  (tree_rules X hX).1 7 (23168,[37,127,607,3583,15583,23167],65) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case585 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,37,127,607,3583,15583],58) R :=
  (tree_rules X hX).2 _ _ _ (23167,181,7) (by rfl) (case583 X hX) (case584 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case586 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,37,127,3583,15583,19423],63) R :=
  (tree_rules X hX).1 7 (131072,[181,37,127,3583,15583,19423],63) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case587 : ∀ a, 64 ≤ a → ∀ R, ¬X a (265142,[181,37,127,3583,15583,19423,131071],80) R :=
  (tree_rules X hX).1 5 (265142,[181,37,127,3583,15583,19423,131071],80) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case588 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,127,15583,19423,131071,265141],81) R :=
  (tree_rules X hX).1 1 (370688,[181,127,15583,19423,131071,265141],81) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case589 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,15583,19423,131071,265141,370687],92) R :=
  (tree_rules X hX).1 1 (524288,[127,15583,19423,131071,265141,370687],92) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case590 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741374,[127,15583,19423,131071,265141,370687,524287],111) R :=
  (tree_rules X hX).1 3 (741374,[127,15583,19423,131071,265141,370687,524287],111) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case591 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[127,15583,19423,131071,265141,524287,741373],112) R :=
  (tree_rules X hX).1 2 (1048574,[127,15583,19423,131071,265141,524287,741373],112) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case592 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[127,15583,19423,131071,265141,741373,1048573],113) R :=
  (tree_rules X hX).1 4 (1994624,[127,15583,19423,131071,265141,741373,1048573],113) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case593 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2121128,[127,19423,131071,265141,741373,1048573,1994623],120) R :=
  (tree_rules X hX).1 1 (2121128,[127,19423,131071,265141,741373,1048573,1994623],120) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case594 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,19423,131071,741373,1048573,1994623,2121127],123) R :=
  (tree_rules X hX).1 6 (4194272,[127,19423,131071,741373,1048573,1994623,2121127],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case595 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[127,19423,741373,1048573,1994623,2121127,4194271],128) R :=
  (tree_rules X hX).1 9 (4194272,[127,19423,741373,1048573,1994623,2121127,4194271],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case596 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2121128,[127,19423,131071,741373,1048573,1994623,2121127],123) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case594 X hX) (case595 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case597 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[127,19423,131071,265141,741373,1048573,1994623],120) R :=
  (tree_rules X hX).2 _ _ _ (2121127,265141,3) (by rfl) (case593 X hX) (case596 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case598 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1048574,[127,15583,19423,131071,265141,741373,1048573],113) R :=
  (tree_rules X hX).2 _ _ _ (1994623,15583,7) (by rfl) (case592 X hX) (case597 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case599 : ∀ a, 64 ≤ a → ∀ R, ¬X a (741374,[127,15583,19423,131071,265141,524287,741373],112) R :=
  (tree_rules X hX).2 _ _ _ (1048573,524287,1) (by rfl) (case591 X hX) (case598 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case600 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[127,15583,19423,131071,265141,370687,524287],111) R :=
  (tree_rules X hX).2 _ _ _ (741373,370687,1) (by rfl) (case590 X hX) (case599 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case601 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[127,15583,19423,131071,265141,370687],92) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case589 X hX) (case600 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case602 : ∀ a, 64 ≤ a → ∀ R, ¬X a (265142,[181,127,15583,19423,131071,265141],81) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case588 X hX) (case601 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case603 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,37,127,3583,15583,19423,131071],80) R :=
  (tree_rules X hX).2 _ _ _ (265141,132571,1) (by rfl) (case587 X hX) (case602 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case604 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[181,37,127,3583,15583,131071,155383],83) R :=
  (tree_rules X hX).1 5 (370688,[181,37,127,3583,15583,131071,155383],83) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case605 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[37,127,3583,15583,131071,155383,370687],94) R :=
  (tree_rules X hX).1 5 (524288,[37,127,3583,15583,131071,155383,370687],94) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case606 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[37,127,3583,15583,131071,155383,370687,524287],113) R :=
  (tree_rules X hX).1 3 (1994624,[37,127,3583,15583,131071,155383,370687,524287],113) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case607 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[37,127,3583,131071,155383,370687,524287,1994623],120) R :=
  (tree_rules X hX).1 3 (4194272,[37,127,3583,131071,155383,370687,524287,1994623],120) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case608 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16969088,[37,127,3583,155383,370687,524287,1994623,4194271],125) R :=
  (tree_rules X hX).1 2 (16969088,[37,127,3583,155383,370687,524287,1994623,4194271],125) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case609 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[127,155383,370687,524287,1994623,4194271,16969087],132) R :=
  (tree_rules X hX).1 2 (33554168,[127,155383,370687,524287,1994623,4194271,16969087],132) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case610 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33938174,[127,155383,370687,524287,1994623,16969087,33554167],135) R :=
  (tree_rules X hX).1 1 (33938174,[127,155383,370687,524287,1994623,16969087,33554167],135) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case611 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[127,155383,370687,524287,1994623,33554167,33938173],136) R :=
  (tree_rules X hX).1 3 (1073733344,[127,155383,370687,524287,1994623,33554167,33938173],136) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case612 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[127,155383,370687,524287,1994623,33938173,1073733343],141) R :=
  (tree_rules X hX).1 6 (1073733344,[127,155383,370687,524287,1994623,33938173,1073733343],141) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case613 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33938174,[127,155383,370687,524287,1994623,33554167,33938173],136) R :=
  (tree_rules X hX).2 _ _ _ (1073733343,33554167,5) (by rfl) (case611 X hX) (case612 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case614 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[127,155383,370687,524287,1994623,16969087,33554167],135) R :=
  (tree_rules X hX).2 _ _ _ (33938173,16969087,1) (by rfl) (case610 X hX) (case613 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case615 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16969088,[127,155383,370687,524287,1994623,4194271,16969087],132) R :=
  (tree_rules X hX).2 _ _ _ (33554167,4194271,3) (by rfl) (case609 X hX) (case614 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case616 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[37,127,3583,155383,370687,524287,1994623,4194271],125) R :=
  (tree_rules X hX).2 _ _ _ (16969087,132571,7) (by rfl) (case608 X hX) (case615 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case617 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[37,127,3583,155383,370687,1994623,4194271,16777183],130) R :=
  (tree_rules X hX).1 6 (16777184,[37,127,3583,155383,370687,1994623,4194271,16777183],130) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case618 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[37,127,3583,155383,370687,524287,1994623,4194271],125) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case616 X hX) (case617 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case619 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3640328,[37,127,3583,131071,155383,370687,524287,1994623],120) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case607 X hX) (case618 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case620 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[37,131071,155383,370687,524287,1994623,3640327],123) R :=
  (tree_rules X hX).1 1 (16777184,[37,131071,155383,370687,524287,1994623,3640327],123) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case621 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[37,131071,155383,370687,1994623,3640327,16777183],128) R :=
  (tree_rules X hX).1 2 (67108352,[37,131071,155383,370687,1994623,3640327,16777183],128) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case622 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189791744,[37,155383,370687,1994623,3640327,16777183,67108351],137) R :=
  (tree_rules X hX).1 7 (189791744,[37,155383,370687,1994623,3640327,16777183,67108351],137) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case623 : ∀ a, 64 ≤ a → ∀ R, ¬X a (189791744,[37,155383,1994623,3640327,16777183,67108351,189791743],146) R :=
  (tree_rules X hX).1 7 (189791744,[37,155383,1994623,3640327,16777183,67108351,189791743],146) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case624 : ∀ a, 64 ≤ a → ∀ R, ¬X a (67108352,[37,155383,370687,1994623,3640327,16777183,67108351],137) R :=
  (tree_rules X hX).2 _ _ _ (189791743,370687,9) (by rfl) (case622 X hX) (case623 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case625 : ∀ a, 64 ≤ a → ∀ R, ¬X a (16777184,[37,131071,155383,370687,1994623,3640327,16777183],128) R :=
  (tree_rules X hX).2 _ _ _ (67108351,131071,9) (by rfl) (case621 X hX) (case624 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case626 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3640328,[37,131071,155383,370687,524287,1994623,3640327],123) R :=
  (tree_rules X hX).2 _ _ _ (16777183,524287,5) (by rfl) (case620 X hX) (case625 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case627 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[37,127,3583,131071,155383,370687,524287,1994623],120) R :=
  (tree_rules X hX).2 _ _ _ (3640327,455041,3) (by rfl) (case619 X hX) (case626 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case628 : ∀ a, 64 ≤ a → ∀ R, ¬X a (524288,[37,127,3583,15583,131071,155383,370687,524287],113) R :=
  (tree_rules X hX).2 _ _ _ (1994623,15583,7) (by rfl) (case606 X hX) (case627 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case629 : ∀ a, 64 ≤ a → ∀ R, ¬X a (370688,[37,127,3583,15583,131071,155383,370687],94) R :=
  (tree_rules X hX).2 _ _ _ (524287,1,19) (by rfl) (case605 X hX) (case628 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case630 : ∀ a, 64 ≤ a → ∀ R, ¬X a (265142,[181,37,127,3583,15583,131071,155383],83) R :=
  (tree_rules X hX).2 _ _ _ (370687,181,11) (by rfl) (case604 X hX) (case629 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case631 : ∀ a, 64 ≤ a → ∀ R, ¬X a (265142,[181,127,15583,131071,155383,265141],84) R :=
  (tree_rules X hX).1 6 (265142,[181,127,15583,131071,155383,265141],84) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case632 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[181,37,127,3583,15583,131071,155383],83) R :=
  (tree_rules X hX).2 _ _ _ (265141,132571,1) (by rfl) (case630 X hX) (case631 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case633 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[181,37,127,3583,15583,19423,131071],80) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case603 X hX) (case632 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case634 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[181,37,127,3583,15583,19423],63) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case586 X hX) (case633 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case635 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[37,127,3583,15583,19423,92671],72) R :=
  (tree_rules X hX).1 7 (155384,[37,127,3583,15583,19423,92671],72) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case636 : ∀ a, 64 ≤ a → ∀ R, ¬X a (155384,[37,127,3583,15583,92671,155383],75) R :=
  (tree_rules X hX).1 10 (155384,[37,127,3583,15583,92671,155383],75) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case637 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[37,127,3583,15583,19423,92671],72) R :=
  (tree_rules X hX).2 _ _ _ (155383,19423,3) (by rfl) (case635 X hX) (case636 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case638 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[37,127,3583,15583,19423,92671,131071],89) R :=
  (tree_rules X hX).1 4 (1994624,[37,127,3583,15583,19423,92671,131071],89) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case639 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[37,127,3583,19423,92671,131071,1994623],96) R :=
  (tree_rules X hX).1 7 (2965472,[37,127,3583,19423,92671,131071,1994623],96) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case640 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[37,127,3583,19423,131071,1994623,2965471],101) R :=
  (tree_rules X hX).1 2 (4194272,[37,127,3583,19423,131071,1994623,2965471],101) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case641 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[37,127,3583,19423,1994623,2965471,4194271],106) R :=
  (tree_rules X hX).1 4 (33554168,[37,127,3583,19423,1994623,2965471,4194271],106) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case642 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[37,127,3583,19423,1994623,2965471,33554167],109) R :=
  (tree_rules X hX).1 5 (1073733344,[37,127,3583,19423,1994623,2965471,33554167],109) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case643 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[37,127,3583,19423,1994623,2965471,1073733343],114) R :=
  (tree_rules X hX).1 7 (1073733344,[37,127,3583,19423,1994623,2965471,1073733343],114) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case644 : ∀ a, 64 ≤ a → ∀ R, ¬X a (636452864,[37,127,3583,19423,1994623,2965471,33554167],109) R :=
  (tree_rules X hX).2 _ _ _ (1073733343,33554167,5) (by rfl) (case642 X hX) (case643 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case645 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1518321152,[37,127,3583,1994623,2965471,33554167,636452863],124) R :=
  (tree_rules X hX).1 4 (1518321152,[37,127,3583,1994623,2965471,33554167,636452863],124) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case646 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1518321152,[37,127,3583,1994623,33554167,636452863,1518321151],133) R :=
  (tree_rules X hX).1 5 (1518321152,[37,127,3583,1994623,33554167,636452863,1518321151],133) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case647 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[37,127,3583,1994623,2965471,33554167,636452863],124) R :=
  (tree_rules X hX).2 _ _ _ (1518321151,2965471,9) (by rfl) (case645 X hX) (case646 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case648 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1073733344,[37,127,3583,1994623,2965471,636452863,1073733343],129) R :=
  (tree_rules X hX).1 6 (1073733344,[37,127,3583,1994623,2965471,636452863,1073733343],129) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case649 : ∀ a, 64 ≤ a → ∀ R, ¬X a (636452864,[37,127,3583,1994623,2965471,33554167,636452863],124) R :=
  (tree_rules X hX).2 _ _ _ (1073733343,33554167,5) (by rfl) (case647 X hX) (case648 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case650 : ∀ a, 64 ≤ a → ∀ R, ¬X a (315740288,[37,127,3583,19423,1994623,2965471,33554167],109) R :=
  (tree_rules X hX).2 _ _ _ (636452863,19423,15) (by rfl) (case644 X hX) (case649 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case651 : ∀ a, 64 ≤ a → ∀ R, ¬X a (315740288,[37,3583,1994623,2965471,33554167,315740287],116) R :=
  (tree_rules X hX).1 3 (315740288,[37,3583,1994623,2965471,33554167,315740287],116) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case652 : ∀ a, 64 ≤ a → ∀ R, ¬X a (33554168,[37,127,3583,19423,1994623,2965471,33554167],109) R :=
  (tree_rules X hX).2 _ _ _ (315740287,2466721,7) (by rfl) (case650 X hX) (case651 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case653 : ∀ a, 64 ≤ a → ∀ R, ¬X a (4194272,[37,127,3583,19423,1994623,2965471,4194271],106) R :=
  (tree_rules X hX).2 _ _ _ (33554167,4194271,3) (by rfl) (case641 X hX) (case652 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case654 : ∀ a, 64 ≤ a → ∀ R, ¬X a (2965472,[37,127,3583,19423,131071,1994623,2965471],101) R :=
  (tree_rules X hX).2 _ _ _ (4194271,131071,5) (by rfl) (case640 X hX) (case653 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case655 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1994624,[37,127,3583,19423,92671,131071,1994623],96) R :=
  (tree_rules X hX).2 _ _ _ (2965471,92671,5) (by rfl) (case639 X hX) (case654 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case656 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1437302,[37,127,3583,15583,19423,92671,131071],89) R :=
  (tree_rules X hX).2 _ _ _ (1994623,15583,7) (by rfl) (case638 X hX) (case655 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case657 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1437302,[127,3583,15583,92671,131071,1437301],90) R :=
  (tree_rules X hX).1 7 (1437302,[127,3583,15583,92671,131071,1437301],90) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case658 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1060568,[37,127,3583,15583,19423,92671,131071],89) R :=
  (tree_rules X hX).2 _ _ _ (1437301,718651,1) (by rfl) (case656 X hX) (case657 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case659 : ∀ a, 64 ≤ a → ∀ R, ¬X a (1060568,[127,15583,19423,92671,131071,1060567],92) R :=
  (tree_rules X hX).1 2 (1060568,[127,15583,19423,92671,131071,1060567],92) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case660 : ∀ a, 64 ≤ a → ∀ R, ¬X a (131072,[37,127,3583,15583,19423,92671,131071],89) R :=
  (tree_rules X hX).2 _ _ _ (1060567,132571,3) (by rfl) (case658 X hX) (case659 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case661 : ∀ a, 64 ≤ a → ∀ R, ¬X a (92672,[37,127,3583,15583,19423,92671],72) R :=
  (tree_rules X hX).2 _ _ _ (131071,1,17) (by rfl) (case637 X hX) (case660 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case662 : ∀ a, 64 ≤ a → ∀ R, ¬X a (19424,[181,37,127,3583,15583,19423],63) R :=
  (tree_rules X hX).2 _ _ _ (92671,181,9) (by rfl) (case634 X hX) (case661 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case663 : ∀ a, 64 ≤ a → ∀ R, ¬X a (15584,[181,37,127,607,3583,15583],58) R :=
  (tree_rules X hX).2 _ _ _ (19423,607,5) (by rfl) (case585 X hX) (case662 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case664 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9398,[181,37,127,487,607,3583],53) R :=
  (tree_rules X hX).2 _ _ _ (15583,487,5) (by rfl) (case574 X hX) (case663 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case665 : ∀ a, 64 ≤ a → ∀ R, ¬X a (9398,[181,487,607,3583,9397],54) R :=
  (tree_rules X hX).1 3 (9398,[181,487,607,3583,9397],54) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case666 : ∀ a, 64 ≤ a → ∀ R, ¬X a (3584,[181,37,127,487,607,3583],53) R :=
  (tree_rules X hX).2 _ _ _ (9397,4699,1) (by rfl) (case664 X hX) (case665 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case667 : ∀ a, 64 ≤ a → ∀ R, ¬X a (608,[181,7,37,127,487,607],44) R :=
  (tree_rules X hX).2 _ _ _ (3583,7,9) (by rfl) (case551 X hX) (case666 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case668 : ∀ a, 64 ≤ a → ∀ R, ¬X a (488,[19,181,7,37,127,487],39) R :=
  (tree_rules X hX).2 _ _ _ (607,19,5) (by rfl) (case488 X hX) (case667 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case669 : ∀ a, 64 ≤ a → ∀ R, ¬X a (128,[19,181,7,37,61,127],36) R :=
  (tree_rules X hX).2 _ _ _ (487,61,3) (by rfl) (case487 X hX) (case668 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case670 : ∀ a, 64 ≤ a → ∀ R, ¬X a (62,[19,181,7,37,61],29) R :=
  (tree_rules X hX).2 _ _ _ (127,1,7) (by rfl) (case478 X hX) (case669 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case671 : ∀ a, 64 ≤ a → ∀ R, ¬X a (38,[19,181,7,31,37],28) R :=
  (tree_rules X hX).2 _ _ _ (61,31,1) (by rfl) (case451 X hX) (case670 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case672 : ∀ a, 64 ≤ a → ∀ R, ¬X a (32,[19,19,181,7,31],27) R :=
  (tree_rules X hX).2 _ _ _ (37,19,1) (by rfl) (case2 X hX) (case671 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case673 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14,[19,19,181,7],22) R :=
  (tree_rules X hX).2 _ _ _ (31,1,5) (by rfl) (case1 X hX) (case672 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case674 : ∀ a, 64 ≤ a → ∀ R, ¬X a (104,[19,19,181,13],23) R :=
  (tree_rules X hX).1 6 (104,[19,19,181,13],23) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case675 : ∀ a, 64 ≤ a → ∀ R, ¬X a (104,[19,19,181,103],26) R :=
  (tree_rules X hX).1 6 (104,[19,19,181,103],26) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case676 : ∀ a, 64 ≤ a → ∀ R, ¬X a (14,[19,19,181,13],23) R :=
  (tree_rules X hX).2 _ _ _ (103,13,3) (by rfl) (case674 X hX) (case675 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem case677 : ∀ a, 64 ≤ a → ∀ R, ¬X a (8,[19,19,181,7],22) R :=
  (tree_rules X hX).2 _ _ _ (13,7,1) (by rfl) (case673 X hX) (case676 X hX)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem fixed_tree_root : ∀ a, 64 ≤ a → ∀ R, ¬X a (6,[19,19,181],19) R :=
  (tree_rules X hX).2 _ _ _ (7,1,3) (by rfl) (case0 X hX) (case677 X hX)

end Core19181Packed

namespace Core19181Packed

/- The mathematical initial state is independent of the evaluator. -/
theorem high_from_no_model (excluded :
  let St := ℕ × List ℕ × ℕ
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let StateBalance (a B D : ℕ) (R : Finset ℕ) : Prop :=
    (2^a+1)*2^B*(∏ p ∈ R,(p+1)) = 5*2^(a+1)*D*(∏ p ∈ R,p)
  let Eligible (q : ℕ) : Prop :=
    7 ≤ q ∧ q % 3 = 1 ∧ q ≠ 19 ∧ q ≠ 181 ∧ q ≠ 8191 ∧ q ≠ 16381
  let Model (a : ℕ) (s : St) (R : Finset ℕ) : Prop :=
    StateBalance a s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 6 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  ∀ a, 64 ≤ a → ∀ R, ¬Model a (6,[19,19,181],19) R)
    {a : ℕ} {S : Finset ℕ} (ha : a%4=2) (hp : ∀ p∈S,p.Prime ∧ p≠2)
    (hout : ∀ p∈S,p∉({19,181}: Finset ℕ))
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p∈S,(p+1))=2^(a+1)*(19^2*181^2 : ℕ)*(∏ p∈S,p)) :
    False := by
  exact excluded a (Core19181.large_exponent hp E ha) (S \ {3,5,8191,16381})
    (@proof_initial_model a S hp hout E ha)

theorem square_balance_closed {a : ℕ} {S : Finset ℕ}
    (hp : ∀ p∈S,p.Prime ∧ p≠2) (hout : ∀p∈S,p∉({19,181}:Finset ℕ))
    (E : (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p∈S,(p+1))=2^(a+1)*(19^2*181^2 : ℕ)*(∏ p∈S,p)) : False := by
  by_cases ha : a%4=2
  · apply high_from_no_model ?_ ha hp hout E
    intro St oddPart Capacity StateBalance Eligible Model
    exact fixed_tree_root Model rfl
  · apply Core19181.OtherResidues.excluded hp hout E
    by_cases odd : a%2=1
    · exact Or.inl (Nat.odd_iff.mpr odd)
    · exact Or.inr (by omega)

theorem square_excluded {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(19^2*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(19^2*181^2 : ℕ)).primeFactors,
        (1+q^(2^a*(19^2*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S,p)) : False := by
  have h2 : 2 ∣ 2^a*(19^2*181^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({19,181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (19^2*181^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [Core19181.sigma_power_two_times (c:=(19^2*181^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    Core19181.core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  apply square_balance_closed hps hout
  change (2^a+1)*((1+19^2)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(19^2*181^2 : ℕ)*(∏ p ∈ S, p)
  calc
    _ = (2*(2^a*(19^2*181^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl


end Core19181Packed

namespace Core19181Packed

/-- No unitary perfect number has odd powerful core `19² · 181²`.
In [section 10](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L766-L797),
@ubuwaits gave the original proof using supporting Lean lemmas and finite
Python computations. This theorem independently verifies the exclusion in Lean
for every exponent of `2`. -/
theorem excluded_unitary_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ (19^2*181^2 : ℕ) := by
  intro hc
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,repr,_⟩ := h
  by_cases hsmall : n.factorization 2 < 5
  · have hdiv : (19^2*181^2 : ℕ) ∣ n := by
      rw [repr]
      exact (dvd_mul_left (19^2*181^2 : ℕ) (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hsmall with e|e|e <;>
      rw [e] at hdiv <;> norm_num at hdiv
  · exact square_excluded (by omega : 0 < n.factorization 2) hp E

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
