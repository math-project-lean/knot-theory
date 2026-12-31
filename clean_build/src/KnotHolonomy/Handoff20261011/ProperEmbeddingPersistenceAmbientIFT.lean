import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual parameter-dependent ambient radial maps, proved by the inverse function theorem. -/

noncomputable section
open Set Function Filter Topology
open scoped ContDiff

namespace KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceAmbientIFT

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Joint := ℝ × E4

def ambientMap (σ : E4 → ℝ) (ε : ℝ) (x : E4) : E4 :=
  Real.exp (-ε * σ x) • x

def jointMap (σ : E4 → ℝ) (q : Joint) : Joint :=
  (q.1, ambientMap σ q.1 q.2)

@[simp] theorem jointMap_clock (σ : E4 → ℝ) (q : Joint) :
    (jointMap σ q).1 = q.1 := rfl

@[simp] theorem ambientMap_zero (σ : E4 → ℝ) (x : E4) :
    ambientMap σ 0 x = x := by simp [ambientMap]

@[simp] theorem jointMap_zero (σ : E4 → ℝ) (x : E4) :
    jointMap σ (0, x) = (0, x) := by simp [jointMap]

/-- The actual derivative is a triangular shear, with its displayed inverse. -/
def shearEquiv (c : ℝ) (x : E4) : Joint ≃L[ℝ] Joint :=
  ({ toFun := fun q => (q.1, q.2 - (q.1 * c) • x)
     invFun := fun q => (q.1, q.2 + (q.1 * c) • x)
     left_inv := by intro q; ext <;> simp
     right_inv := by intro q; ext <;> simp
     map_add' := by
       intro q r
       ext <;> simp [add_mul, add_smul] <;> abel
     map_smul' := by
       intro a q
       ext <;> simp [smul_sub, smul_smul, mul_assoc] } : Joint ≃ₗ[ℝ] Joint).toContinuousLinearEquiv

@[simp] theorem shearEquiv_apply (c : ℝ) (x : E4) (q : Joint) :
    shearEquiv c x q = (q.1, q.2 - (q.1 * c) • x) := rfl

/-- Only the scalar function's smoothness on its actual open domain is needed. -/
theorem jointMap_contDiffOn (σ : E4 → ℝ) {V : Set E4}
    (hσ : ContDiffOn ℝ ∞ σ V) :
    ContDiffOn ℝ ∞ (jointMap σ) (Prod.snd ⁻¹' V) := by
  have hs : ContDiffOn ℝ ∞ (fun q : Joint => σ q.2) (Prod.snd ⁻¹' V) :=
    hσ.comp contDiff_snd.contDiffOn (fun _ h => h)
  exact contDiff_fst.contDiffOn.prodMk
    (((contDiff_fst.contDiffOn.neg.mul hs).exp).smul contDiff_snd.contDiffOn)

/-- At zero parameter, all derivatives of sigma disappear from the triangular derivative. -/
theorem jointMap_hasFDerivAt_zero (σ : E4 → ℝ) {x : E4}
    (hσ : DifferentiableAt ℝ σ x) :
    HasFDerivAt (jointMap σ) (shearEquiv (σ x) x : Joint →L[ℝ] Joint) (0, x) := by
  have hs := hσ.hasFDerivAt.comp (0, x) (hasFDerivAt_snd :
    HasFDerivAt (Prod.snd : Joint → E4) (ContinuousLinearMap.snd ℝ ℝ E4) (0, x))
  have he := ((hasFDerivAt_fst : HasFDerivAt (Prod.fst : Joint → ℝ)
    (ContinuousLinearMap.fst ℝ ℝ E4) (0, x)).neg.mul hs).exp
  have hh := (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Joint → ℝ)
    (ContinuousLinearMap.fst ℝ ℝ E4) (0, x)).prodMk
    (he.smul (hasFDerivAt_snd : HasFDerivAt (Prod.snd : Joint → E4)
      (ContinuousLinearMap.snd ℝ ℝ E4) (0, x)))
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext <;> simp [shearEquiv, Function.comp_def, neg_smul, smul_smul, mul_comm, sub_eq_add_neg]

section LocalIFT
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace A]

/-- Local-domain version of the smooth IFT; both smoothness claims use true chart domains. -/
theorem exists_local_smooth_inverse_chart {g : A → B} {a : A} {V : Set A}
    (hV : IsOpen V) (ha : a ∈ V) (hg : ContDiffOn ℝ ∞ g V)
    (L : A ≃L[ℝ] B) (hL : HasFDerivAt g (L : A →L[ℝ] B) a) :
    ∃ e : OpenPartialHomeomorph A B,
      (∀ z, e z = g z) ∧ a ∈ e.source ∧ e.source ⊆ V ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hAt : ContDiffAt ℝ ∞ g a := hg.contDiffAt (hV.mem_nhds ha)
  let e₀ := hAt.toOpenPartialHomeomorph g hL (by simp)
  let U : Set A := V ∩ {z | ∃ T : A ≃L[ℝ] B, (T : A →L[ℝ] B) = fderiv ℝ g z}
  have hU : IsOpen U :=
    (hg.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage
      hV ContinuousLinearEquiv.isOpen
  let e := e₀.restrOpen U hU
  have he : ∀ z, e z = g z := fun _ => rfl
  have hea : a ∈ e.source :=
    ⟨hAt.mem_toOpenPartialHomeomorph_source hL (by simp), ha, L, hL.fderiv.symm⟩
  have hsub : e.source ⊆ V := fun _ hz => hz.2.1
  have hforward : ContDiffOn ℝ ∞ e e.source := hg.mono hsub
  refine ⟨e, he, hea, hsub, hforward, ?_⟩
  intro y hy
  have hx := e.map_target hy
  obtain ⟨T, hT⟩ := hx.2.2
  have hgx : ContDiffAt ℝ ∞ g (e.symm y) := hg.contDiffAt (hV.mem_nhds hx.2.1)
  apply (e.contDiffAt_symm (f₀' := T) hy ?_ hgx).contDiffWithinAt
  rw [hT]
  exact (hgx.differentiableAt (by simp)).hasFDerivAt

end LocalIFT

/-- The actual five-dimensional IFT chart, supplied from scalar smoothness alone. -/
theorem exists_joint_chart (σ : E4 → ℝ) {x : E4} {V : Set E4}
    (hV : IsOpen V) (hx : x ∈ V) (hσ : ContDiffOn ℝ ∞ σ V) :
    ∃ e : OpenPartialHomeomorph Joint Joint,
      (∀ q, e q = jointMap σ q) ∧ (0, x) ∈ e.source ∧
      e.source ⊆ Prod.snd ⁻¹' V ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  exact exists_local_smooth_inverse_chart (hV.preimage continuous_snd) hx
    (jointMap_contDiffOn σ hσ) (shearEquiv (σ x) x)
    (jointMap_hasFDerivAt_zero σ ((hσ.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)))

/-- A single open rectangle works for all sufficiently small parameters. -/
theorem exists_uniform_source_rectangle (e : OpenPartialHomeomorph Joint Joint)
    {x : E4} (hx : (0, x) ∈ e.source) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
      Ioo (-δ) δ ×ˢ U ⊆ e.source := by
  obtain ⟨J, U, hJ, hU, h0, hxU, hrect⟩ := isOpen_prod_iff.mp e.open_source 0 x hx
  obtain ⟨l, u, hbounds, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds h0)
  let δ : ℝ := min (-l) u
  have hδ : 0 < δ := lt_min (neg_pos.mpr hbounds.1) hbounds.2
  refine ⟨δ, hδ, U, hU, hxU, ?_⟩
  rintro ⟨ε, y⟩ ⟨hε, hy⟩
  apply hrect
  refine ⟨hsub ⟨?_, ?_⟩, hy⟩
  · have hm : δ ≤ -l := min_le_left _ _
    linarith [hε.1]
  · have hm : δ ≤ u := min_le_right _ _
    exact hε.2.trans_le hm

namespace ClockSlice

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- The first coordinate is preserved wherever the partial homeomorphism is defined. -/
def PreservesClock (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) : Prop :=
  EqOn (fun p => (e p).1) Prod.fst e.source

/-- A clock-preserving forward formula gives clock preservation of the local map. -/
theorem preservesClock_of_eqOn
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (forward : (ℝ × E) → (ℝ × E))
    (he : EqOn forward e e.source) (hforward : ∀ p, (forward p).1 = p.1) :
    PreservesClock e := by
  intro p hp
  change (e p).1 = p.1
  exact (congrArg Prod.fst (he hp)).symm.trans (hforward p)

/-- The inverse also preserves the first coordinate on the target. -/
theorem inverse_fst
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    {p : ℝ × E} (hp : p ∈ e.target) : (e.symm p).1 = p.1 := by
  have h := hc (e.map_target hp)
  have hinv := congrArg Prod.fst (e.right_inv hp)
  exact h.symm.trans hinv

/-- The inverse clock property is an `EqOn` statement on the inverse source. -/
theorem preservesClock_symm
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e) :
    PreservesClock e.symm := by
  intro p hp
  exact inverse_fst e hc hp

/-- A fixed-time pair reconstructed from the image is the whole image. -/
theorem mk_image_snd
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    {ε : ℝ} {x : E} (hx : (ε, x) ∈ e.source) :
    (ε, (e (ε, x)).2) = e (ε, x) := by
  apply Prod.ext
  · exact (hc hx).symm
  · rfl

/-- The corresponding reconstruction for the inverse. -/
theorem mk_inverse_snd
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    {ε : ℝ} {y : E} (hy : (ε, y) ∈ e.target) :
    (ε, (e.symm (ε, y)).2) = e.symm (ε, y) := by
  apply Prod.ext
  · exact (inverse_fst e hc hy).symm
  · rfl

/-- Restrict a clock-preserving local homeomorphism to one time coordinate. -/
def slice
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) : OpenPartialHomeomorph E E where
  toFun x := (e (ε, x)).2
  invFun y := (e.symm (ε, y)).2
  source := {x | (ε, x) ∈ e.source}
  target := {y | (ε, y) ∈ e.target}
  map_source' := by
    intro x hx
    change (ε, (e (ε, x)).2) ∈ e.target
    rw [mk_image_snd e hc hx]
    exact e.map_source hx
  map_target' := by
    intro y hy
    change (ε, (e.symm (ε, y)).2) ∈ e.source
    rw [mk_inverse_snd e hc hy]
    exact e.map_target hy
  left_inv' := by
    intro x hx

    rw [mk_image_snd e hc hx]
    exact congrArg Prod.snd (e.left_inv hx)
  right_inv' := by
    intro y hy

    rw [mk_inverse_snd e hc hy]
    exact congrArg Prod.snd (e.right_inv hy)
  continuousOn_toFun := by
    exact (e.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => hx)).snd
  continuousOn_invFun := by
    exact (e.continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun y hy => hy)).snd
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)

@[simp] theorem slice_source
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) : (slice e hc ε).source = {x | (ε, x) ∈ e.source} := rfl

@[simp] theorem slice_target
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) : (slice e hc ε).target = {y | (ε, y) ∈ e.target} := rfl

@[simp] theorem slice_apply
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) (x : E) : slice e hc ε x = (e (ε, x)).2 := rfl

@[simp] theorem slice_symm_apply
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) (y : E) : (slice e hc ε).symm y = (e.symm (ε, y)).2 := rfl

/-- A direct constructor taking equality with the clock-preserving forward formula. -/
def sliceOfEqOn
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (forward : (ℝ × E) → (ℝ × E))
    (he : EqOn forward e e.source) (hforward : ∀ p, (forward p).1 = p.1)
    (ε : ℝ) : OpenPartialHomeomorph E E :=
  slice e (preservesClock_of_eqOn e forward he hforward) ε

end Topological

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of the ambient map restricts to smoothness on each fixed-time source. -/
theorem contDiffOn_slice
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) (hs : ContDiffOn ℝ ∞ (fun p => e p) e.source) :
    ContDiffOn ℝ ∞ (fun x => slice e hc ε x) (slice e hc ε).source := by
  have hinc : ContDiff ℝ ∞ (fun x : E => (ε, x)) :=
    contDiff_const.prodMk contDiff_id
  exact (hs.comp hinc.contDiffOn (fun x hx => hx)).snd

/-- Smoothness of the ambient inverse restricts to the inverse fixed-time map. -/
theorem contDiffOn_slice_symm
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (hc : PreservesClock e)
    (ε : ℝ) (hs : ContDiffOn ℝ ∞ (fun p => e.symm p) e.target) :
    ContDiffOn ℝ ∞ (fun y => (slice e hc ε).symm y) (slice e hc ε).target := by
  have hinc : ContDiff ℝ ∞ (fun y : E => (ε, y)) :=
    contDiff_const.prodMk contDiff_id
  exact (hs.comp hinc.contDiffOn (fun y hy => hy)).snd

end Smooth

end ClockSlice

/-- Clock preservation of the actual joint inverse follows from its right inverse law. -/
theorem actual_inverse_clock (σ : E4 → ℝ) (e : OpenPartialHomeomorph Joint Joint)
    (he : ∀ q, e q = jointMap σ q) {q : Joint} (hq : q ∈ e.target) :
    (e.symm q).1 = q.1 := by
  calc
    (e.symm q).1 = (jointMap σ (e.symm q)).1 := rfl
    _ = (e (e.symm q)).1 := congrArg Prod.fst (he (e.symm q)).symm
    _ = q.1 := congrArg Prod.fst (e.right_inv hq)

/-- The generated actual joint chart has a clock-preserving smooth inverse. -/
theorem exists_clock_preserving_joint_chart (σ : E4 → ℝ) {x : E4} {V : Set E4}
    (hV : IsOpen V) (hx : x ∈ V) (hσ : ContDiffOn ℝ ∞ σ V) :
    ∃ e : OpenPartialHomeomorph Joint Joint,
      (∀ q, e q = jointMap σ q) ∧ (0, x) ∈ e.source ∧
      e.source ⊆ Prod.snd ⁻¹' V ∧
      (∀ q ∈ e.target, (e.symm q).1 = q.1) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨e, he, hxS, hsub, hF, hI⟩ := exists_joint_chart σ hV hx hσ
  exact ⟨e, he, hxS, hsub, fun _ hq => actual_inverse_clock σ e he hq, hF, hI⟩

/-- Scalar smoothness alone constructs actual ambient local diffeomorphisms for a
common spatial neighborhood and a common interval of parameters. -/
theorem exists_uniform_ambient_slices (σ : E4 → ℝ) {x : E4} {V : Set E4}
    (hV : IsOpen V) (hx : x ∈ V) (hσ : ContDiffOn ℝ ∞ σ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      ∀ ε ∈ Ioo (-δ) δ, ∃ e : OpenPartialHomeomorph E4 E4,
        U ⊆ e.source ∧ (∀ y, e y = ambientMap σ ε y) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨e, he, hxS, hsub, hF, hI⟩ := exists_joint_chart σ hV hx hσ
  obtain ⟨δ, hδ, U, hU, hxU, hrect⟩ := exists_uniform_source_rectangle e hxS
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hUV : U ⊆ V := by
    intro y hy
    have hyS : (0, y) ∈ e.source := hrect ⟨h0, hy⟩
    exact hsub hyS
  have hc : ClockSlice.PreservesClock e :=
    ClockSlice.preservesClock_of_eqOn e (jointMap σ) (fun q _ => (he q).symm)
      (jointMap_clock σ)
  refine ⟨δ, hδ, U, hU, hxU, hUV, ?_⟩
  intro ε hε
  refine ⟨ClockSlice.slice e hc ε, ?_, ?_,
    ClockSlice.contDiffOn_slice e hc ε hF, ClockSlice.contDiffOn_slice_symm e hc ε hI⟩
  · intro y hy
    exact hrect ⟨hε, hy⟩
  · intro y
    change (e (ε, y)).2 = ambientMap σ ε y
    rw [he]
    rfl

/-- Globally smooth scalar functions are a special case of the actual local construction. -/
theorem exists_uniform_ambient_slices_of_contDiff (σ : E4 → ℝ) (x : E4)
    (hσ : ContDiff ℝ ∞ σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
      ∀ ε ∈ Ioo (-δ) δ, ∃ e : OpenPartialHomeomorph E4 E4,
        U ⊆ e.source ∧ (∀ y, e y = ambientMap σ ε y) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨δ, hδ, U, hU, hxU, _, hslices⟩ :=
    exists_uniform_ambient_slices σ isOpen_univ (mem_univ x) hσ.contDiffOn
  exact ⟨δ, hδ, U, hU, hxU, hslices⟩

end KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceAmbientIFT




