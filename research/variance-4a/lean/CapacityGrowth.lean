import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace CapAssembly

open scoped Pointwise
abbrev F := ZMod 3

/-- Source cap convention: all zero-sum triples are constant. -/
def ZeroSumCap {V : Type*} [AddCommGroup V] (C : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+y+z=0 → x=y ∧ y=z

theorem triple_zero {V : Type*} [AddCommGroup V] [Module F V] (x : V) :
    x+x+x=0 := by
  have h3 : ((3:ℕ):F) = 0 := by decide
  have h : ((3:ℕ):F) • x = 0 := by rw [h3,zero_smul]
  rw [Nat.cast_smul_eq_nsmul] at h
  simpa [three_nsmul,add_assoc] using h

/-- The source convention really is Mathlib ThreeAPFree in characteristic 3. -/
theorem cap_iff_threeAPFree {V : Type*} [AddCommGroup V] [Module F V] (C : Set V) :
    ZeroSumCap C ↔ ThreeAPFree C := by
  constructor
  · intro h x hx y hy z hz he
    have h3 := triple_zero y
    have ht : x+y+z=0 := by
      calc
        x+y+z = x+z+y := by abel
        _ = 0 := by rw [he,h3]
    exact (h x hx y hy z hz ht).1
  · intro h x hx y hy z hz he
    have h3 := triple_zero y
    have ht : x+z=y+y := by
      abel_nf at he h3 ⊢
      grind
    have hxy := h hx hy hz ht
    refine ⟨hxy,?_⟩
    rw [hxy] at ht
    exact (add_left_cancel ht).symm

/-- A linear equivalence preserves the zero-sum-cap property. -/
theorem map_cap {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (e : V ≃ₗ[F] W) (C : Set V) (hC : ZeroSumCap C) :
    ZeroSumCap (e '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
  have hxyz : x+y+z=0 := by
    apply e.injective
    simpa only [map_add,map_zero] using he
  obtain ⟨hxy,hyz⟩ := hC x hx y hy z hz hxyz
  exact ⟨congrArg e hxy,congrArg e hyz⟩

theorem prod_cap {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (C : Set V) (B : Set W) (hC : ZeroSumCap C) (hB : ZeroSumCap B) :
    ZeroSumCap (C ×ˢ B) := by
  intro x hx y hy z hz h
  have h1 := hC _ hx.1 _ hy.1 _ hz.1 (congrArg Prod.fst h)
  have h2 := hB _ hx.2 _ hy.2 _ hz.2 (congrArg Prod.snd h)
  exact ⟨Prod.ext h1.1 h2.1,Prod.ext h1.2 h2.2⟩

/-- Quotient-survival condition used in Lu Proposition kernel: no nonconstant
triple of retained records has sum in the kernel K. -/
def Survives {V : Type*} [AddCommGroup V] [Module F V]
    (K : Submodule F V) (C : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+y+z ∈ K → x=y ∧ y=z

theorem quotient_cap {V : Type*} [AddCommGroup V] [Module F V]
    (K : Submodule F V) (C : Set V) (hC : Survives K C) :
    ZeroSumCap (K.mkQ '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
  have hk : K.mkQ (x+y+z)=0 := by simpa only [map_add] using he
  have hk' : x+y+z ∈ K := by
    simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hk
  obtain ⟨hxy,hyz⟩ := hC x hx y hy z hz hk'
  exact ⟨congrArg K.mkQ hxy,congrArg K.mkQ hyz⟩

/-- Repeated records provide the injectivity test as in Lu. -/
theorem quotient_injOn {V : Type*} [AddCommGroup V] [Module F V]
    (K : Submodule F V) (C : Set V) (hC : Survives K C) :
    Set.InjOn K.mkQ C := by
  intro x hx y hy he
  have hk : K.mkQ (x+x+y)=0 := by
    rw [map_add,map_add,← he]
    exact triple_zero _
  have hk' : x+x+y∈K := by
    simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hk
  exact (hC x hx x hx y hy hk').2

/-- Cap-product inflation: a quotient with a surviving set of size |C|,
times any cap B inside the kernel, gives an actual cap of size |C|*|B|
back in the original vector space. -/
theorem inflate {V : Type*} [AddCommGroup V] [Module F V]
    (K : Submodule F V) (C : Finset V) (B : Finset K)
    (hC : Survives K (C : Set V)) (hB : ZeroSumCap (B : Set K)) :
    ∃ A : Finset V, ThreeAPFree (A : Set V) ∧ A.card=C.card*B.card := by
  classical
  obtain ⟨E⟩ := quotient_prod_linearEquiv K
  let Q := C.image K.mkQ
  have hQcard : Q.card=C.card := Finset.card_image_of_injOn (quotient_injOn K (C : Set V) hC)
  have hQcap : ZeroSumCap (Q : Set (V ⧸ K)) := by
    simpa only [Q,Finset.coe_image] using quotient_cap K (C : Set V) hC
  let A := (Q ×ˢ B).map E.toEquiv.toEmbedding
  refine ⟨A,?_ ,?_⟩
  · apply (cap_iff_threeAPFree _).1
    have hh := map_cap E ((Q : Set (V ⧸ K)) ×ˢ (B : Set K)) (prod_cap _ _ hQcap hB)
    simpa only [A,Finset.coe_map,Equiv.toEmbedding_apply,LinearEquiv.coe_toEquiv,
      Finset.coe_product] using hh
  · simp only [A,Finset.card_map,Finset.card_product,hQcard]

/-- Actual finite-dimensional kernel-size form in terms of a cap in F3^k. -/
theorem inflate_from_finrank {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (K : Submodule F V) (C : Finset V)
    (B : Finset (Fin (Module.finrank F K) → F))
    (hC : Survives K (C : Set V))
    (hB : ThreeAPFree (B : Set (Fin (Module.finrank F K) → F))) :
    ∃ A : Finset V, ThreeAPFree (A : Set V) ∧ A.card=C.card*B.card := by
  classical
  let e : K ≃ₗ[F] (Fin (Module.finrank F K) → F) := (Module.finBasis F K).equivFun
  let B' := B.map e.symm.toEquiv.toEmbedding
  have hB' : ZeroSumCap (B' : Set K) := by
    have h := map_cap e.symm (B : Set (Fin (Module.finrank F K) → F)) ((cap_iff_threeAPFree _).2 hB)
    simpa only [B',Finset.coe_map,Equiv.toEmbedding_apply,LinearEquiv.coe_toEquiv] using h
  obtain ⟨A,hA,hcard⟩ := inflate K C B' hC hB'
  exact ⟨A,hA,by simpa only [B',Finset.card_map] using hcard⟩

#print axioms triple_zero
#print axioms cap_iff_threeAPFree
#print axioms map_cap
#print axioms prod_cap
#print axioms quotient_cap
#print axioms quotient_injOn
#print axioms inflate
#print axioms inflate_from_finrank




/-- Exact cap number on F3^n, using Mathlib's audited 3AP-free maximum. -/
noncomputable def capCount (n : ℕ) : ℕ := by
  classical
  exact addRothNumber (Finset.univ : Finset (Fin n → F))

theorem capCount_attained (n : ℕ) :
    ∃ A : Finset (Fin n → F), ThreeAPFree (A : Set (Fin n → F)) ∧ A.card=capCount n := by
  classical
  obtain ⟨A,_,hc,hA⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → F))
  exact ⟨A,hA,hc⟩

theorem capCount_bounds (n : ℕ) : 1 ≤ capCount n ∧ capCount n ≤ 3^n := by
  classical
  constructor
  · have hA : ThreeAPFree (({0} : Finset (Fin n → F)) : Set (Fin n → F)) := by simp
    have h := hA.le_addRothNumber (Finset.subset_univ _)
    simpa only [Finset.card_singleton,capCount] using h
  · have h := addRothNumber_le (Finset.univ : Finset (Fin n → F))
    simpa only [capCount,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

/-- Disjoint coordinate product of cap sets of actual dimensions m,n. -/
theorem capCount_supermul (m n : ℕ) : capCount m*capCount n ≤ capCount (m+n) := by
  classical
  obtain ⟨A,hA,ha⟩ := capCount_attained m
  obtain ⟨B,hB,hb⟩ := capCount_attained n
  let e₁ := (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) F F).symm
  let e₂ : (Fin m ⊕ Fin n → F) ≃ₗ[F] (Fin (m+n) → F) :=
    LinearEquiv.piCongrLeft' F (fun _ : Fin m ⊕ Fin n => F) finSumFinEquiv
  let e := e₁.trans e₂
  let C := (A ×ˢ B).map e.toEquiv.toEmbedding
  have hc : C.card=capCount m*capCount n := by simp only [C,Finset.card_map,Finset.card_product,ha,hb]
  have hC : ThreeAPFree (C : Set (Fin (m+n) → F)) := by
    apply (cap_iff_threeAPFree _).1
    have h := map_cap e _ (prod_cap _ _ ((cap_iff_threeAPFree _).2 hA) ((cap_iff_threeAPFree _).2 hB))
    simpa only [C,Finset.coe_map,Finset.coe_product,Equiv.toEmbedding_apply,LinearEquiv.coe_toEquiv] using h
  have h := hC.le_addRothNumber (Finset.subset_univ _)
  simpa only [capCount,hc] using h

/-- A block with rate lam yields a fixed positive all-length constant.
The remainder contributes a single bounded multiplicative loss. -/
theorem block_to_all (A : ℕ → ℝ)
    (hone : ∀ n,1≤A n) (hmul : ∀ m n,A m*A n≤A (m+n))
    (lam : ℝ) (hl : 1≤lam) (m : ℕ) (hm : 0<m)
    (hblock : lam^m≤A m) :
    ∀ n, lam^n/lam^m≤A n := by
  have hpow : ∀ q : ℕ, lam^(m*q)≤A (m*q) := by
    intro q
    induction q with
    | zero => simpa using hone 0
    | succ q ih =>
      rw [Nat.mul_succ,pow_add]
      exact (mul_le_mul ih hblock (pow_nonneg (by linarith) _) ((hone _).trans' (by norm_num))).trans (hmul _ _)
  intro n
  have hr : n%m<m := Nat.mod_lt _ hm
  have hnl : m*(n/m)+n%m=n := Nat.div_add_mod n m
  have ha : A (m*(n/m))≤A n := by
    have h := hmul (m*(n/m)) (n%m)
    rw [hnl] at h
    have hh : A (m*(n/m))*1≤A (m*(n/m))*A (n%m) :=
      mul_le_mul_of_nonneg_left (hone _) (by linarith [hone (m*(n/m))])
    linarith
  have h1 : lam^n≤A n*lam^m := by
    rw [← hnl,pow_add,hnl]
    exact mul_le_mul ((hpow _).trans ha) (pow_le_pow_right₀ hl hr.le) (by positivity)
      (by linarith [hone n])
  exact (div_le_iff₀ (pow_pos (by linarith) _)).2 h1

/-- Supremum of the actual finite-dimensional F3 cap roots. -/
noncomputable def rates : Set ℝ :=
  {r | ∃ n : ℕ, 0<n ∧ r=(capCount n:ℝ)^(1/(n:ℝ))}

noncomputable def capacity : ℝ := sSup rates

theorem rates_nonempty : rates.Nonempty := ⟨_,1,by decide,rfl⟩

theorem rates_bdd : BddAbove rates := by
  refine ⟨3,?_⟩
  rintro a ⟨n,hn,rfl⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hbound : (capCount n:ℝ) ≤ 3^n := by exact_mod_cast (capCount_bounds n).2
  calc
    _ ≤ ((3:ℝ)^n)^(1/(n:ℝ)) := Real.rpow_le_rpow (by positivity) hbound (by positivity)
    _ = 3 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)]
      rw [show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one]

theorem capacity_upper (n : ℕ) (hn : 0<n) :
    (capCount n:ℝ)≤capacity^n := by
  have hroot : (capCount n:ℝ)^(1/(n:ℝ))≤capacity :=
    le_csSup rates_bdd ⟨n,hn,rfl⟩
  have hrootpos : 0≤(capCount n:ℝ)^(1/(n:ℝ)) := by positivity
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have h := pow_le_pow_left₀ hrootpos hroot n
  rw [← Real.rpow_mul_natCast (by positivity : 0≤(capCount n:ℝ))] at h
  rw [show 1/(n:ℝ)*(n:ℝ)=1 by field_simp, Real.rpow_one] at h
  exact h

/-- Lu words.tex rate convention, supplied for the actual F3 cap number:
any 1<lam<capacity has a single positive factor valid at every length. -/
theorem cap_rate_all_lengths (lam : ℝ) (h1 : 1<lam) (h : lam<capacity) :
    ∃ c : ℝ, 0<c ∧ ∀ n, c*lam^n≤(capCount n:ℝ) := by
  unfold capacity at h
  obtain ⟨t,⟨m,hm,ht⟩,hl⟩ := (lt_csSup_iff rates_bdd rates_nonempty).1 h
  rw [ht] at hl
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hp := pow_le_pow_left₀ (by linarith : 0≤lam) hl.le m
  rw [← Real.rpow_mul_natCast (by positivity : 0≤(capCount m:ℝ))] at hp
  rw [show 1/(m:ℝ)*(m:ℝ)=1 by field_simp,Real.rpow_one] at hp
  have hc := block_to_all (fun n => (capCount n:ℝ))
    (fun n => by exact_mod_cast (capCount_bounds n).1)
    (fun m n => by exact_mod_cast capCount_supermul m n)
    lam h1.le m hm hp
  refine ⟨(lam^m)⁻¹,by positivity,?_⟩
  intro n
  rw [mul_comm,← div_eq_mul_inv]
  exact hc n

#print axioms capCount_attained
#print axioms capCount_bounds
#print axioms capCount_supermul
#print axioms block_to_all
#print axioms rates_bdd
#print axioms capacity_upper
#print axioms cap_rate_all_lengths


theorem capCount_one_lower : 2≤capCount 1 := by
  classical
  let B : Finset (Fin 1 → F) := {0,1}
  have hne : (0 : Fin 1 → F) ≠ 1 := by
    intro h
    have hh := congrFun h (0:Fin 1)
    exact (zero_ne_one (α:=F)) hh
  have hc : B.card=2 := by simp [B,hne]
  have hB : ThreeAPFree (B : Set (Fin 1 → F)) := by
    intro a ha b hb c hc he
    simp only [B,Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
    all_goals try rfl
    all_goals
      have hh := congrFun he (0:Fin 1)
      simp only [Pi.add_apply,Pi.zero_apply,Pi.one_apply] at hh
      exfalso
      first
      | exact (by decide : ¬ ((0:F)+0=1+1)) hh
      | exact (by decide : ¬ ((0:F)+1=1+1)) hh
      | exact (by decide : ¬ ((1:F)+0=0+0)) hh
      | exact (by decide : ¬ ((1:F)+1=0+0)) hh
  have h := hB.le_addRothNumber (Finset.subset_univ _)
  simpa only [capCount,hc] using h

theorem capacity_ge_two : 2≤capacity := by
  have hc := capacity_upper 1 (by decide)
  have h : (2:ℝ)≤(capCount 1:ℝ) := by exact_mod_cast capCount_one_lower
  simpa only [pow_one] using h.trans hc

theorem inflate_max_kernel {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (K : Submodule F V) (C : Finset V)
    (hC : Survives K (C : Set V)) :
    ∃ A : Finset V, ThreeAPFree (A : Set V) ∧
      A.card=C.card*capCount (Module.finrank F K) := by
  obtain ⟨B,hB,hcard⟩ := capCount_attained (Module.finrank F K)
  obtain ⟨A,hA,ha⟩ := inflate_from_finrank K C B hC hB
  exact ⟨A,hA,by rw [ha,hcard]⟩

#print axioms capCount_one_lower
#print axioms capacity_ge_two
#print axioms inflate_max_kernel

end CapAssembly
