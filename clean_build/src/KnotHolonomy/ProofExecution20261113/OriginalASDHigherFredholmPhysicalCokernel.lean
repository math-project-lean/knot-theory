import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set Function Filter ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace Topology MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

universe u v w z s

def original_compatible_low_and_higher_asd_graphs_have_exact_range_and_fredholm_indexExpected : Prop :=
    ∀ (X₁ : Type u) (Y₀ : Type v) (Xₘ : Type w) (Yₘ : Type z)
      [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
      [NormedAddCommGroup Xₘ] [InnerProductSpace ℝ Xₘ] [CompleteSpace Xₘ]
      [NormedAddCommGroup Yₘ] [InnerProductSpace ℝ Yₘ] [CompleteSpace Yₘ],
    ∀ (Q₁ : X₁ →L[ℝ] Y₀) (Qₘ : Xₘ →L[ℝ] Yₘ)
      (iX : Xₘ →L[ℝ] X₁) (iY : Yₘ →L[ℝ] Y₀),
      Q₁.IsFredholm → Function.Injective iX → Function.Injective iY → DenseRange iY →
      iY.comp Qₘ = Q₁.comp iX →
      (∀ (u : X₁) (f : Yₘ), Q₁ u = iY f → ∃ a : Xₘ, iX a = u) →
      (Qₘ.ker.map iX.toLinearMap = Q₁.ker) ∧
      (Qₘ.range = Q₁.range.comap iY.toLinearMap) ∧
      Qₘ.IsFredholm ∧ Qₘ.index = Q₁.index ∧
      ∃ J : Qₘ.ker ≃L[ℝ] Q₁.ker, ∀ a : Qₘ.ker, (J a : X₁) = iX (a : Xₘ)

def original_physical_l2_annihilator_gives_higher_gram_and_a_bounded_range_inverseExpected : Prop :=
    ∀ (X₁ : Type u) (Y₀ : Type v) (Xₘ : Type w) (Yₘ : Type z)
      [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
      [NormedAddCommGroup Xₘ] [InnerProductSpace ℝ Xₘ] [CompleteSpace Xₘ]
      [NormedAddCommGroup Yₘ] [InnerProductSpace ℝ Yₘ] [CompleteSpace Yₘ],
    ∀ (Q₁ : X₁ →L[ℝ] Y₀) (Qₘ : Xₘ →L[ℝ] Yₘ) (iY : Yₘ →L[ℝ] Y₀)
      (core : Submodule ℝ Yₘ),
      Q₁.IsFredholm → Qₘ.IsFredholm → Qₘ.range = Q₁.range.comap iY.toLinearMap →
      Dense (iY '' (core : Set Yₘ)) →
    ∃ (c : ℕ) (z : Fin c → Y₀),
      Orthonormal ℝ z ∧ Submodule.span ℝ (Set.range z) = Q₁.rangeᗮ ∧
      let C := EuclideanSpace ℝ (Fin c)
      ∃ (ell : Yₘ →L[ℝ] C) (G : C ≃L[ℝ] C) (S : C →L[ℝ] Yₘ) (R : Yₘ →L[ℝ] Xₘ),
        (∀ (f : Yₘ) (i : Fin c), ell f i = inner ℝ (z i) (iY f)) ∧
        ell.ker = Qₘ.range ∧
        (∀ a : C, S a ∈ core ∧ ell (S a) = a) ∧
        G.toContinuousLinearMap = ell.comp ell.adjoint ∧
        (∀ a : C, a ≠ 0 → 0 < inner ℝ a (G a)) ∧
        (∀ f : Yₘ, R f ∈ Qₘ.kerᗮ ∧ Qₘ (R f) = f - S (ell f)) ∧
        (∀ (l : Yₘ →L[ℝ] ℝ), (∀ u : Xₘ, l (Qₘ u) = 0) ↔
          ∃! a : C, ∀ f : Yₘ, l f = inner ℝ a (ell f)) ∧
        let proj := ell.adjoint.comp (G.symm.toContinuousLinearMap.comp ell)
        proj.comp proj = proj ∧ proj.adjoint = proj ∧ proj.ker = Qₘ.range ∧ proj.range = Qₘ.rangeᗮ

def original_exterior_and_product_duals_use_the_same_true_target_adjointExpected : Prop :=
    ∀ (Xₙ : Type u) (Xc : Type v) (Yₙ : Type w) (Yₑ : Type z) (Yc : Type s)
      [NormedAddCommGroup Xₙ] [InnerProductSpace ℝ Xₙ] [CompleteSpace Xₙ]
      [NormedAddCommGroup Xc] [InnerProductSpace ℝ Xc] [CompleteSpace Xc]
      [NormedAddCommGroup Yₙ] [InnerProductSpace ℝ Yₙ] [CompleteSpace Yₙ]
      [NormedAddCommGroup Yₑ] [InnerProductSpace ℝ Yₑ] [CompleteSpace Yₑ]
      [NormedAddCommGroup Yc] [InnerProductSpace ℝ Yc] [CompleteSpace Yc],
    ∀ (Qₙ : Xₙ →L[ℝ] Yₙ) (S : Yₑ ≃L[ℝ] Yₙ) (Iin : Xₙ ≃L[ℝ] Xc) (Iout : Yₙ ≃L[ℝ] Yc),
    let Qₑ := S.symm.toContinuousLinearMap.comp Qₙ
    let Qc := Iout.toContinuousLinearMap.comp (Qₙ.comp Iin.symm.toContinuousLinearMap)
    let Zₙ := Qₙ.rangeᗮ
    let Zₑ := Qₑ.rangeᗮ
    let Zc := Qc.rangeᗮ
    (∀ z : Yₙ, S.toContinuousLinearMap.adjoint z ∈ Zₑ ↔ z ∈ Zₙ) ∧
    (∀ z : Yc, Iout.toContinuousLinearMap.adjoint z ∈ Zₙ ↔ z ∈ Zc) ∧
    (∀ (z : Yₙ) (f : Yₑ), inner ℝ z (S f) =
      inner ℝ (S.toContinuousLinearMap.adjoint z) f) ∧
    (∀ (z : Yc) (f : Yₙ), inner ℝ z (Iout f) =
      inner ℝ (Iout.toContinuousLinearMap.adjoint z) f) ∧
    (Qₙ.IsFredholm → Qₑ.IsFredholm ∧ Qc.IsFredholm ∧
      Qₑ.index = Qₙ.index ∧ Qc.index = Qₙ.index) ∧
    ∃ (NE : Zₙ ≃L[ℝ] Zₑ) (CN : Zc ≃L[ℝ] Zₙ) (K : Qc.ker ≃L[ℝ] Qₙ.ker),
      (∀ z : Zₙ, (NE z : Yₑ) = S.toContinuousLinearMap.adjoint (z : Yₙ)) ∧
      (∀ z : Zc, (CN z : Yₙ) = Iout.toContinuousLinearMap.adjoint (z : Yc)) ∧
      (∀ z : Zₙ, (CN.symm z : Yc) = Iout.symm.toContinuousLinearMap.adjoint (z : Yₙ)) ∧
      (∀ u : Qc.ker, (K u : Xₙ) = Iin.symm (u : Xc))

def original_inverse_weight_cancels_only_in_the_physical_dual_pairingExpected : Prop :=
    ∀ (M : Type u) [MeasurableSpace M] (μ : Measure M)
      (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
    ∀ (φ : M → ℝ) (z f : M → F), (∀ x, 0 < φ x) →
    let ψ := fun x => (φ x)⁻¹ • z x
    let physical := fun x => φ x • f x
    (∀ x : M, inner ℝ (ψ x) (physical x) = inner ℝ (z x) (f x)) ∧
      (Integrable (fun x => inner ℝ (ψ x) (physical x)) μ ↔
       Integrable (fun x => inner ℝ (z x) (f x)) μ) ∧
      (∫ x, inner ℝ (ψ x) (physical x) ∂μ) = ∫ x, inner ℝ (z x) (f x) ∂μ


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY21:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY21_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def adjointEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) : F ≃L[ℝ] E where
  toLinearMap := e.toContinuousLinearMap.adjoint.toLinearMap
  invFun := e.symm.toContinuousLinearMap.adjoint
  left_inv := by
    intro x
    change e.symm.toContinuousLinearMap.adjoint (e.toContinuousLinearMap.adjoint x) = x
    have h : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ F := by ext y; simp
    have hh := congrArg (fun T : F →L[ℝ] F => T.adjoint x) h
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hh
  right_inv := by
    intro x
    change e.toContinuousLinearMap.adjoint (e.symm.toContinuousLinearMap.adjoint x) = x
    have h : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap = ContinuousLinearMap.id ℝ E := by ext y; simp
    have hh := congrArg (fun T : E →L[ℝ] E => T.adjoint x) h
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hh
  continuous_toFun := e.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := e.symm.toContinuousLinearMap.adjoint.continuous

private theorem mem_range_orthogonal_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : E →L[ℝ] F) (z : F) :
    z ∈ Q.rangeᗮ ↔ ∀ x, inner ℝ z (Q x) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h x; exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩; exact h x

private def restrictEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (h : ∀ x, e x ∈ Q ↔ x ∈ P) : P ≃L[ℝ] Q :=
  e.ofSubmodules P Q (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).mpr hx
    · intro hy
      exact ⟨e.symm y, (h _).mp (by simpa using hy), by simp⟩)

run_cmd recordBoundary "INVERSE_WEIGHT_BEGIN"

theorem original_inverse_weight_cancels_only_in_the_physical_dual_pairing :
    original_inverse_weight_cancels_only_in_the_physical_dual_pairingExpected.{u,v} := by
  intro M _ μ F _ _ φ z f hφ ψ physical
  have h (x : M) : inner ℝ (ψ x) (physical x) = inner ℝ (z x) (f x) := by
    dsimp [ψ, physical]
    rw [inner_smul_left, inner_smul_right]
    simp [ne_of_gt (hφ x)]
  exact ⟨h, by simp only [h], by simp only [h]⟩

run_cmd recordBoundary "PHYSICAL_DUALS_BEGIN"

theorem original_exterior_and_product_duals_use_the_same_true_target_adjoint :
    original_exterior_and_product_duals_use_the_same_true_target_adjointExpected.{u,v,w,z,s} := by
  intro Xn Xc Yn Ye Yc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q S Iin Iout Qe Qc Zn Ze Zc
  have he (z : Yn) : S.toContinuousLinearMap.adjoint z ∈ Ze ↔ z ∈ Zn := by
    simp only [Ze, Zn, mem_range_orthogonal_iff]
    simp [Qe, adjoint_inner_left]
  have hc (z : Yc) : Iout.toContinuousLinearMap.adjoint z ∈ Zn ↔ z ∈ Zc := by
    simp only [Zn, Zc, mem_range_orthogonal_iff, adjoint_inner_left]
    constructor
    · intro h x; exact h (Iin.symm x)
    · intro h x; simpa [Qc] using h (Iin x)
  have hk (x : Xc) : Iin.symm x ∈ Q.ker ↔ x ∈ Qc.ker := by
    change Q (Iin.symm x) = 0 ↔ Iout (Q (Iin.symm x)) = 0
    exact Iout.map_eq_zero_iff.symm
  let NE := restrictEquiv (adjointEquiv S) Zn Ze he
  let CN := restrictEquiv (adjointEquiv Iout) Zc Zn hc
  let K := restrictEquiv Iin.symm Qc.ker Q.ker hk
  refine ⟨he, hc, ?_, ?_, ?_, NE, CN, K, ?_, ?_, ?_, ?_⟩
  · intro z f; exact (S.toContinuousLinearMap.adjoint_inner_left f z).symm
  · intro z f; exact (Iout.toContinuousLinearMap.adjoint_inner_left f z).symm
  · intro hQ
    have hE : Qe.IsFredholm := S.symm.isFredholm.comp hQ
    have hC : Qc.IsFredholm := Iout.isFredholm.comp (hQ.comp Iin.symm.isFredholm)
    refine ⟨hE, hC, ?_, ?_⟩
    · change (S.symm.toContinuousLinearMap.comp Q).index = Q.index
      rw [S.symm.isFredholm.index_comp hQ,
        show S.symm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective S.symm.bijective,
        zero_add]
    · change (Iout.toContinuousLinearMap.comp (Q.comp Iin.symm.toContinuousLinearMap)).index = Q.index
      rw [Iout.isFredholm.index_comp (hQ.comp Iin.symm.isFredholm),
        hQ.index_comp Iin.symm.isFredholm,
        show Iout.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective Iout.bijective,
        show Iin.symm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective Iin.symm.bijective,
        zero_add, add_zero]
  · intro z; rfl
  · intro z; rfl
  · intro z; rfl
  · intro x; rfl


private theorem finite_annihilator {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Q : E →L[ℝ] F) (hQ : Q.IsFredholm) : FiniteDimensional ℝ Q.rangeᗮ := by
  letI := hQ.finite_coker
  letI : CompleteSpace Q.range := hQ.isClosed_range.isComplete.completeSpace_coe
  let e := Q.range.quotientEquivOfIsCompl Q.rangeᗮ Q.range.isCompl_orthogonal
  exact FiniteDimensional.of_surjective e.toLinearMap e.surjective

private theorem finite_dense_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (h : DenseRange T) : Surjective T := by
  intro y
  have hy := h y
  change y ∈ closure (T.range : Set F) at hy
  rw [T.range.closed_of_finiteDimensional.closure_eq] at hy
  exact hy

run_cmd recordBoundary "HIGHER_FREDHOLM_BEGIN"

theorem original_compatible_low_and_higher_asd_graphs_have_exact_range_and_fredholm_index :
    original_compatible_low_and_higher_asd_graphs_have_exact_range_and_fredholm_indexExpected.{u,v,w,z} := by
  intro X₁ Y₀ Xm Ym _ _ _ _ _ _ _ _ _ _ _ _ Q₁ Qm iX iY hQ hiX hiY hd hc hlift
  have hc' (x : Xm) : iY (Qm x) = Q₁ (iX x) := congrArg (fun T : Xm →L[ℝ] Y₀ => T x) hc
  have hker : Qm.ker.map iX.toLinearMap = Q₁.ker := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change Q₁ (iX a) = 0
      rw [← hc', show Qm a = 0 from ha, map_zero]
    · intro hx
      obtain ⟨a, ha⟩ := hlift x 0 (by simpa using hx)
      refine ⟨a, ?_, ha⟩
      change Qm a = 0
      apply hiY
      rw [map_zero, hc', ha]
      exact hx
  have hrange : Qm.range = Q₁.range.comap iY.toLinearMap := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨iX a, (hc' a).symm⟩
    · rintro ⟨u, hu⟩
      change Q₁ u = iY f at hu
      obtain ⟨a, ha⟩ := hlift u f hu
      exact ⟨a, hiY ((hc' a).trans (by simpa only [ha] using hu))⟩
  let kmap : Qm.ker →L[ℝ] Q₁.ker :=
    (iX.comp Qm.ker.subtypeL).codRestrict Q₁.ker (by
      intro a
      change Q₁ (iX (a : Xm)) = 0
      rw [← hc', show Qm a = 0 from a.property, map_zero])
  have hki : Injective kmap := by
    intro a b hab
    exact Subtype.ext (hiX (congrArg Subtype.val hab))
  have hks : Surjective kmap := by
    intro x
    obtain ⟨a, ha, he⟩ := show (x : X₁) ∈ Qm.ker.map iX.toLinearMap by rw [hker]; exact x.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  letI := hQ.finite_ker
  letI : FiniteDimensional ℝ Qm.ker := FiniteDimensional.of_injective kmap.toLinearMap hki
  let J := ContinuousLinearEquiv.ofBijective kmap
    (LinearMap.ker_eq_bot.mpr hki) (LinearMap.range_eq_top.mpr hks)
  letI : FiniteDimensional ℝ Q₁.rangeᗮ := finite_annihilator Q₁ hQ
  letI : CompleteSpace Q₁.range := hQ.isClosed_range.isComplete.completeSpace_coe
  let P : Y₀ →L[ℝ] Q₁.rangeᗮ := Q₁.rangeᗮ.orthogonalProjectionOnto
  have hPs : Surjective P := fun y => ⟨y, by simp [P]⟩
  have hPk : P.ker = Q₁.range := by simp [P, Submodule.orthogonal_orthogonal, hQ.isClosed_range.submodule_topologicalClosure_eq]
  let L := P.comp iY
  have hLs : Surjective L := finite_dense_surjective L.toLinearMap
    (hPs.denseRange.comp hd P.continuous)
  have hLk : L.ker = Qm.range := by
    rw [hrange]
    ext f
    change iY f ∈ P.ker ↔ iY f ∈ Q₁.range
    rw [hPk]
  let eL := L.toLinearMap.quotKerEquivOfSurjective hLs
  let eP := P.toLinearMap.quotKerEquivOfSurjective hPs
  have hfin : FiniteDimensional ℝ (Ym ⧸ Qm.range) := by
    rw [← hLk]
    exact FiniteDimensional.of_injective eL.toLinearMap eL.injective
  letI := hfin
  have hclosed : IsClosed (Qm.range : Set Ym) := by
    rw [hrange]
    exact hQ.isClosed_range.preimage iY.continuous
  letI : CompleteSpace Qm.range := hclosed.isComplete.completeSpace_coe
  letI : CompleteSpace Qm.ker := Qm.isClosed_ker.isComplete.completeSpace_coe
  have hQm : Qm.IsFredholm := by
    refine ⟨?_, hclosed, inferInstance, inferInstance, ?_⟩
    · apply Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mpr
      exact Qm.rangeRestrict.isQuotientMap (by
        intro y; obtain ⟨x, hx⟩ := y.property; exact ⟨x, Subtype.ext hx⟩)
    · exact ⟨Qm.ker.orthogonalProjectionOnto,
        fun x => Qm.ker.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  have hdim : Module.finrank ℝ (Ym ⧸ Qm.range) = Module.finrank ℝ (Y₀ ⧸ Q₁.range) := by
    have dL : Module.finrank ℝ (Ym ⧸ Qm.range) = Module.finrank ℝ Q₁.rangeᗮ := by
      have hh := eL.finrank_eq
      rw [hLk] at hh
      exact hh
    have dP : Module.finrank ℝ (Y₀ ⧸ Q₁.range) = Module.finrank ℝ Q₁.rangeᗮ := by
      have hh := eP.finrank_eq
      rw [hPk] at hh
      exact hh
    exact dL.trans dP.symm
  refine ⟨hker, hrange, hQm, ?_, J, fun a => rfl⟩
  change Qm.toLinearMap.index = Q₁.toLinearMap.index
  rw [LinearMap.index, LinearMap.index, J.toLinearEquiv.finrank_eq, hdim]


private theorem orthogonal_range_inverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Q : E →L[ℝ] F) (hQ : Q.IsFredholm) :
    ∃ A : Q.range →L[ℝ] E, ∀ f : Q.range, A f ∈ Q.kerᗮ ∧ Q (A f) = f := by
  letI : CompleteSpace Q.ker := Q.isClosed_ker.isComplete.completeSpace_coe
  letI : CompleteSpace Q.range := hQ.isClosed_range.isComplete.completeSpace_coe
  let T : Q.kerᗮ →L[ℝ] Q.range := (Q.domRestrict Q.kerᗮ).codRestrict Q.range
    (fun x => ⟨x, rfl⟩)
  have hzero (x : Q.kerᗮ) (hx : T x = 0) : x = 0 := by
    have hxk : (x : E) ∈ Q.ker := congrArg Subtype.val hx
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((Q.ker.mem_orthogonal x).mp x.property x hxk)
  have hi : Injective T := by
    intro x y h
    have hz := hzero (x-y) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp hz
  have hs : Surjective T := by
    rintro ⟨f, x, rfl⟩
    refine ⟨⟨x-Q.ker.starProjection x, Q.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    apply Subtype.ext
    change Q (x-Q.ker.starProjection x) = Q x
    rw [map_sub, show Q (Q.ker.starProjection x) = 0 from Q.ker.starProjection_apply_mem x, sub_zero]
  let e := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨Q.kerᗮ.subtypeL.comp e.symm.toContinuousLinearMap, ?_⟩
  intro f
  exact ⟨(e.symm f).property, congrArg Subtype.val (e.apply_symm_apply f)⟩

private theorem surjective_gram {F C : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]
    [FiniteDimensional ℝ C]
    (ell : F →L[ℝ] C) (hs : Surjective ell) :
    ∃ G : C ≃L[ℝ] C,
      G.toContinuousLinearMap = ell.comp ell.adjoint ∧
      (∀ a : C, a ≠ 0 → 0 < inner ℝ a (G a)) ∧
      let proj := ell.adjoint.comp (G.symm.toContinuousLinearMap.comp ell)
      proj.comp proj = proj ∧ proj.adjoint = proj ∧
        proj.ker = ell.ker ∧ proj.range = ell.kerᗮ := by
  have hadjzero (a : C) (ha : ell.adjoint a = 0) : a = 0 := by
    obtain ⟨f, hf⟩ := hs a
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      inner ℝ a a = inner ℝ a (ell f) := by rw [hf]
      _ = inner ℝ (ell.adjoint a) f := (ell.adjoint_inner_left f a).symm
      _ = 0 := by rw [ha, inner_zero_left]
  let B := ell.comp ell.adjoint
  have hBzero (a : C) (ha : B a = 0) : a = 0 := by
    apply hadjzero a
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [ell.adjoint_inner_right, show ell (ell.adjoint a) = 0 from ha, inner_zero_left]
  have hi : Injective B := by
    intro a b h
    exact sub_eq_zero.mp (hBzero (a-b) (by rw [map_sub, h, sub_self]))
  have hBs : Surjective B := LinearMap.surjective_of_injective hi
  let G := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hBs)
  have hG (a : C) : G a = ell (ell.adjoint a) := rfl
  have hpos (a : C) (ha : a ≠ 0) : 0 < inner ℝ a (G a) := by
    rw [hG, ← ell.adjoint_inner_left]
    exact real_inner_self_pos.mpr (fun h => ha (hadjzero a h))
  let proj := ell.adjoint.comp (G.symm.toContinuousLinearMap.comp ell)
  have hp (f : F) : ell (proj f) = ell f := G.apply_symm_apply (ell f)
  have hmem (f : F) : proj f ∈ ell.kerᗮ := by
    apply (ell.ker.mem_orthogonal' _).mpr
    intro x hx
    change inner ℝ (ell.adjoint (G.symm (ell f))) x = 0
    rw [ell.adjoint_inner_left]
    change inner ℝ (G.symm (ell f)) (ell x) = 0
    rw [show ell x = 0 from hx, inner_zero_right]
  have hdiff (f : F) : f-proj f ∈ ell.ker := by
    change ell (f-proj f) = 0
    rw [map_sub, hp, sub_self]
  have hproj : proj = ell.kerᗮ.starProjection := by
    ext f
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem f)
    intro x hx
    exact (ell.ker.mem_orthogonal _).mp hx _ (hdiff f)
  refine ⟨G, rfl, hpos, ?_⟩
  change proj.comp proj = proj ∧ proj.adjoint = proj ∧ proj.ker = ell.ker ∧ proj.range = ell.kerᗮ
  rw [hproj]
  refine ⟨?_, ?_, ?_, Submodule.range_starProjection _⟩
  · ext x
    change ell.kerᗮ.starProjection (ell.kerᗮ.starProjection x) = ell.kerᗮ.starProjection x
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  · exact isSelfAdjoint_starProjection ell.kerᗮ
  · simp

run_cmd recordBoundary "PHYSICAL_GRAM_BEGIN"

theorem original_physical_l2_annihilator_gives_higher_gram_and_a_bounded_range_inverse :
    original_physical_l2_annihilator_gives_higher_gram_and_a_bounded_range_inverseExpected.{u,v,w,z} := by
  intro X₁ Y₀ Xm Ym _ _ _ _ _ _ _ _ _ _ _ _ Q₁ Qm iY core hQ₁ hQm hrange hd
  letI : CompleteSpace Q₁.range := hQ₁.isClosed_range.isComplete.completeSpace_coe
  letI : FiniteDimensional ℝ Q₁.rangeᗮ := finite_annihilator Q₁ hQ₁
  let Z := Q₁.rangeᗮ
  let c := Module.finrank ℝ Z
  let b : OrthonormalBasis (Fin c) ℝ Z := stdOrthonormalBasis ℝ Z
  let z : Fin c → Y₀ := fun i => b i
  have hz : Orthonormal ℝ z := by
    exact b.orthonormal.comp_linearIsometry Z.subtypeₗᵢ
  have hspan : Submodule.span ℝ (Set.range z) = Z := by
    have hh := congrArg (Submodule.map Z.subtype) b.toBasis.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hh
    exact hh
  let C := EuclideanSpace ℝ (Fin c)
  let P : Y₀ →L[ℝ] Z := Z.orthogonalProjectionOnto
  let L : Y₀ →L[ℝ] C := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp P
  let ell : Ym →L[ℝ] C := L.comp iY
  have hPs : Surjective P := fun y => ⟨y, by simp [P]⟩
  have hLs : Surjective L := b.repr.surjective.comp hPs
  have hLk : L.ker = Q₁.range := by
    ext y
    change b.repr (P y) = 0 ↔ y ∈ Q₁.range
    rw [b.repr.map_eq_zero_iff]
    change P y = 0 ↔ y ∈ Q₁.range
    simp [P, Z, Submodule.orthogonal_orthogonal, hQ₁.isClosed_range.submodule_topologicalClosure_eq]
  have hellk : ell.ker = Qm.range := by
    rw [hrange]
    ext f
    change L (iY f) = 0 ↔ iY f ∈ Q₁.range
    change iY f ∈ L.ker ↔ _
    rw [hLk]
  let T : core →L[ℝ] C := ell.comp core.subtypeL
  have hTd : DenseRange T := by
    have hd' : DenseRange (fun a : core => iY (a : Ym)) := by
      change Dense (Set.range (fun a : core => iY (a : Ym)))
      convert hd using 1
      ext y; simp
    exact hLs.denseRange.comp hd' L.continuous
  have hTs : Surjective T := finite_dense_surjective T.toLinearMap hTd
  obtain ⟨s, hs⟩ := T.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hTs)
  let S : C →L[ℝ] Ym := core.subtypeL.comp s.toContinuousLinearMap
  have hS (a : C) : S a ∈ core ∧ ell (S a) = a := by
    exact ⟨(s a).property, LinearMap.congr_fun hs a⟩
  have hells : Surjective ell := fun a => ⟨S a, (hS a).2⟩
  obtain ⟨G, hG, hpos, hproj⟩ := surjective_gram ell hells
  obtain ⟨A, hA⟩ := orthogonal_range_inverse Qm hQm
  let rem : Ym →L[ℝ] Qm.range :=
    (ContinuousLinearMap.id ℝ Ym - S.comp ell).codRestrict Qm.range (by
      intro f
      rw [← hellk]
      change ell (f-S (ell f)) = 0
      rw [map_sub, (hS _).2, sub_self])
  let R : Ym →L[ℝ] Xm := A.comp rem
  refine ⟨c, z, hz, hspan, ell, G, S, R, ?_, hellk, hS, hG, hpos, ?_, ?_, ?_⟩
  · intro f i
    change b.repr (P (iY f)) i = inner ℝ (b i : Y₀) (iY f)
    rw [b.repr_apply_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (iY f)
  · intro f
    exact hA (rem f)
  · intro l
    constructor
    · intro hl
      let k : C →L[ℝ] ℝ := l.comp S
      let a : C := (InnerProductSpace.toDual ℝ C).symm k
      have ha (f : Ym) : l f = inner ℝ a (ell f) := by
        have hz : l (f-S (ell f)) = 0 := by
          obtain ⟨u, hu⟩ := (rem f).property
          change Qm u = f-S (ell f) at hu
          rw [← hu]; exact hl u
        rw [map_sub, sub_eq_zero] at hz
        rw [hz, InnerProductSpace.toDual_symm_apply]
        rfl
      refine ⟨a, ha, ?_⟩
      intro a' ha'
      apply ext_inner_right ℝ
      intro t
      obtain ⟨f, rfl⟩ := hells t
      exact (ha' f).symm.trans (ha f)
    · rintro ⟨a, ha, _⟩ u
      rw [ha]
      have hqu : ell (Qm u) = 0 := by
        change Qm u ∈ ell.ker
        rw [hellk]; exact ⟨u, rfl⟩
      rw [hqu, inner_zero_right]
  · simpa only [hellk] using hproj

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
