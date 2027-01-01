import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Generic product constructions. The boundary, atlas, and metric are parameters;
the original physical inputs are supplied by the side-specific GG41 modules. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set
open scoped ContDiff Pointwise

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

abbrev BoundaryCoord := Fin 3 → ℝ
abbrev Model := BoundaryCoord × ℝ

def rawTranslate {Y : Type*} (a : ℝ) (p : Y × ℝ) : Y × ℝ := (p.1, p.2 + a)

@[simp] theorem rawTranslate_fst {Y : Type*} (a : ℝ) (p : Y × ℝ) :
    (rawTranslate a p).1 = p.1 := rfl

@[simp] theorem rawTranslate_snd {Y : Type*} (a : ℝ) (p : Y × ℝ) :
    (rawTranslate a p).2 = p.2 + a := rfl

@[simp] theorem rawTranslate_zero {Y : Type*} (p : Y × ℝ) : rawTranslate 0 p = p := by
  simp [rawTranslate]

theorem rawTranslate_comp {Y : Type*} (a b : ℝ) (p : Y × ℝ) :
    rawTranslate b (rawTranslate a p) = rawTranslate (a + b) p := by
  simp [rawTranslate, add_assoc]

@[simp] theorem rawTranslate_inverse {Y : Type*} (a : ℝ) (p : Y × ℝ) :
    rawTranslate (-a) (rawTranslate a p) = p := by simp [rawTranslate]

def timeTranslation (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun t := t + a
  invFun t := t - a
  left_inv t := add_sub_cancel_right t a
  right_inv t := sub_add_cancel t a
  continuous_toFun := continuous_id.add_const a
  continuous_invFun := continuous_id.sub continuous_const

def chart {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) :
    OpenPartialHomeomorph (Y × ℝ) Model :=
  e.prod (timeTranslation a).toOpenPartialHomeomorph

@[simp] theorem chart_apply {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) (p : Y × ℝ) :
    chart e a p = (e p.1, p.2 + a) := rfl

@[simp] theorem chart_symm_apply {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) (q : Model) :
    (chart e a).symm q = (e.symm q.1, q.2 - a) := rfl

@[simp] theorem chart_source {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) :
    (chart e a).source = e.source ×ˢ (univ : Set ℝ) := rfl

@[simp] theorem chart_target {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) :
    (chart e a).target = e.target ×ˢ (univ : Set ℝ) := rfl

theorem chart_left_inv {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) (p : Y × ℝ)
    (hp : p.1 ∈ e.source) : (chart e a).symm (chart e a p) = p :=
  (chart e a).left_inv ⟨hp, mem_univ _⟩

theorem chart_right_inv {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a : ℝ) (q : Model)
    (hq : q.1 ∈ e.target) : chart e a ((chart e a).symm q) = q :=
  (chart e a).right_inv ⟨hq, mem_univ _⟩

theorem chart_translate {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (p : Y × ℝ) :
    chart e a (rawTranslate b p) = rawTranslate b (chart e a p) := by
  simp [rawTranslate, add_right_comm]

theorem chart_transition_apply {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (q : Model) :
    ((chart e a).symm.trans (chart f b)) q = (f (e.symm q.1), q.2 + (b-a)) := by
  change (f (e.symm q.1), (q.2-a)+b) = _
  congr 1
  ring

theorem chart_transition_source {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (q : Model) :
    q ∈ ((chart e a).symm.trans (chart f b)).source ↔
      q.1 ∈ e.target ∧ e.symm q.1 ∈ f.source := by
  change ((q.1 ∈ e.target ∧ q.2 ∈ (univ : Set ℝ)) ∧
    e.symm q.1 ∈ f.source ∧ q.2-a ∈ (univ : Set ℝ)) ↔ _
  simp

def timeTail (a c : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun t := t+a
  invFun t := t-a
  source := Ioi c
  target := Ioi (c+a)
  map_source' := by intro t ht;change c+a<t+a;change c<t at ht;linarith
  map_target' := by intro t ht;change c < t-a;change c+a < t at ht;linarith
  left_inv' := by intro t _;exact add_sub_cancel_right t a
  right_inv' := by intro t _;exact sub_add_cancel t a
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_id.add_const a).continuousOn
  continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn

def tailChart {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a c : ℝ) :
    OpenPartialHomeomorph (Y × ℝ) Model := e.prod (timeTail a c)

@[simp] theorem tailChart_source {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a c : ℝ) :
    (tailChart e a c).source = e.source ×ˢ Ioi c := rfl

@[simp] theorem tailChart_target {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a c : ℝ) :
    (tailChart e a c).target = e.target ×ˢ Ioi (c+a) := rfl

@[simp] theorem tailChart_apply {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a c : ℝ) (p : Y × ℝ) :
    tailChart e a c p = (e p.1,p.2+a) := rfl

@[simp] theorem tailChart_symm_apply {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y BoundaryCoord) (a c : ℝ) (q : Model) :
    (tailChart e a c).symm q = (e.symm q.1,q.2-a) := rfl

def liftMap (f : BoundaryCoord → BoundaryCoord) (a : ℝ) (p : Model) : Model :=
  (f p.1,p.2+a)

def liftDerivative (L : BoundaryCoord →L[ℝ] BoundaryCoord) : Model →L[ℝ] Model :=
  L.prodMap (ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem liftDerivative_apply (L : BoundaryCoord →L[ℝ] BoundaryCoord) (v : Model) :
    liftDerivative L v = (L v.1,v.2) := rfl

theorem liftMap_hasFDerivAt (f : BoundaryCoord → BoundaryCoord)
    (a : ℝ) (p : Model) (L : BoundaryCoord →L[ℝ] BoundaryCoord)
    (hf : HasFDerivAt f L p.1) :
    HasFDerivAt (liftMap f a) (liftDerivative L) p := by
  exact (hf.comp p hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add_const a)

theorem liftMap_fderiv_apply (f : BoundaryCoord → BoundaryCoord)
    (a : ℝ) (p v : Model) (hf : DifferentiableAt ℝ f p.1) :
    fderiv ℝ (liftMap f a) p v = (fderiv ℝ f p.1 v.1,v.2) := by
  rw [(liftMap_hasFDerivAt f a p _ hf.hasFDerivAt).fderiv]
  rfl

theorem liftMap_contDiff (f : BoundaryCoord → BoundaryCoord) (a : ℝ) (k : ℕ∞ω)
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (liftMap f a) :=
  (hf.comp contDiff_fst).prodMk (contDiff_snd.add contDiff_const)

theorem liftMap_contDiffOn (f : BoundaryCoord → BoundaryCoord) (a : ℝ) (k : ℕ∞ω)
    (s : Set BoundaryCoord) (hf : ContDiffOn ℝ k f s) :
    ContDiffOn ℝ k (liftMap f a) (s ×ˢ (univ : Set ℝ)) := by
  apply (hf.comp contDiff_fst.contDiffOn (by intro p hp;exact hp.1)).prodMk
  exact (contDiff_snd.add contDiff_const).contDiffOn

theorem rawTranslate_hasFDerivAt (a : ℝ) (p : Model) :
    HasFDerivAt (rawTranslate a : Model → Model) (ContinuousLinearMap.id ℝ Model) p := by
  have hf := liftMap_hasFDerivAt id a p (ContinuousLinearMap.id ℝ BoundaryCoord)
    (hasFDerivAt_id p.1)
  have hmap : liftMap id a = (rawTranslate a : Model → Model) := rfl
  have hder : liftDerivative (ContinuousLinearMap.id ℝ BoundaryCoord) =
      ContinuousLinearMap.id ℝ Model := by ext v <;> rfl
  rw [hmap, hder] at hf
  exact hf

theorem rawTranslate_fderiv (a : ℝ) (p : Model) :
    fderiv ℝ (rawTranslate a : Model → Model) p = ContinuousLinearMap.id ℝ Model :=
  (rawTranslate_hasFDerivAt a p).fderiv

theorem rawTranslate_contDiff (a : ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (rawTranslate a : Model → Model) := by
  exact contDiff_fst.prodMk (contDiff_snd.add contDiff_const)

theorem rawTranslate_both_slots (a : ℝ) (p u v : Model) :
    fderiv ℝ (rawTranslate a : Model → Model) p u = u ∧
      fderiv ℝ (rawTranslate a : Model → Model) p v = v := by
  simp [rawTranslate_fderiv]

theorem iteratedFDeriv_rawTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Model → F) (a : ℝ) (k : ℕ) (p : Model) :
    iteratedFDeriv ℝ k (fun q => f (rawTranslate a q)) p =
      iteratedFDeriv ℝ k f (rawTranslate a p) := by
  simpa [rawTranslate, Prod.add_def] using
    (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) k ((0 : BoundaryCoord),a) p)

theorem iteratedFDeriv_rawTranslate_slots {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Model → F) (a : ℝ) (k : ℕ) (p : Model)
    (v : Fin k → Model) :
    iteratedFDeriv ℝ k (fun q => f (rawTranslate a q)) p v =
      iteratedFDeriv ℝ k f (rawTranslate a p) v := by
  rw [iteratedFDeriv_rawTranslate]

def productForm (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ) :
    Model →L[ℝ] Model →L[ℝ] ℝ :=
  g.bilinearComp (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ)
    (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ) +
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ) (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ)

@[simp] theorem productForm_apply (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (u v : Model) : productForm g u v = g u.1 v.1 + u.2*v.2 := rfl

theorem productForm_symm (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (hg : ∀ u v, g u v = g v u) (u v : Model) :
    productForm g u v = productForm g v u := by
  simp only [productForm_apply, hg u.1 v.1, mul_comm]

theorem productForm_pos (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (hg : ∀ u, u ≠ 0 → 0 < g u u) (v : Model) (hv : v ≠ 0) :
    0 < productForm g v v := by
  rw [productForm_apply]
  by_cases h : v.1 = 0
  · have h2 : v.2 ≠ 0 := by intro h2;apply hv;exact Prod.ext h h2
    simpa [h] using (mul_self_pos.mpr h2)
  · exact add_pos_of_pos_of_nonneg (hg v.1 h) (mul_self_nonneg v.2)

@[simp] theorem productForm_dt_unit (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ) :
    productForm g (0,1) (0,1) = 1 := by simp

@[simp] theorem productForm_mixed_left (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (u : BoundaryCoord) (s : ℝ) : productForm g (u,0) (0,s) = 0 := by simp

@[simp] theorem productForm_mixed_right (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (u : BoundaryCoord) (s : ℝ) : productForm g (0,s) (u,0) = 0 := by simp

theorem productForm_lift_both_slots
    (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (f : BoundaryCoord → BoundaryCoord) (a : ℝ) (p u v : Model)
    (hf : DifferentiableAt ℝ f p.1) :
    productForm g (fderiv ℝ (liftMap f a) p u) (fderiv ℝ (liftMap f a) p v) =
      g (fderiv ℝ f p.1 u.1) (fderiv ℝ f p.1 v.1) + u.2*v.2 := by
  rw [liftMap_fderiv_apply f a p u hf, liftMap_fderiv_apply f a p v hf]
  rfl

def productGram (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks g 0 0 1

theorem productGram_det (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (productGram g).det = g.det := by
  simp [productGram, Matrix.det_fromBlocks_zero₂₁]

theorem productGram_absolute_density (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt |(productGram g).det| = Real.sqrt |g.det| := by rw [productGram_det]

def rawReflection {Y : Type*} (p : Y × ℝ) : Y × ℝ := (p.1,-p.2)

def reflectionDerivative : Model →L[ℝ] Model :=
  (ContinuousLinearMap.id ℝ BoundaryCoord).prodMap (-ContinuousLinearMap.id ℝ ℝ)

theorem rawReflection_hasFDerivAt (p : Model) :
    HasFDerivAt (rawReflection : Model → Model) reflectionDerivative p := by
  change HasFDerivAt (reflectionDerivative : Model → Model) reflectionDerivative p
  exact reflectionDerivative.hasFDerivAt

theorem rawReflection_fderiv_apply (p v : Model) :
    fderiv ℝ (rawReflection : Model → Model) p v = (v.1,-v.2) := by
  rw [(rawReflection_hasFDerivAt p).fderiv]
  rfl

def reflectionMatrix : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem reflectionMatrix_det : reflectionMatrix.det = -1 := by
  simp [reflectionMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product
