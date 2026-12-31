import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
import KnotHolonomy.ProofExecution20261021.Task0304ActualContractibleRelativeBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Equiv

/-!
Actual small product-ball patches in one physical normal chart.
The ambient patch and punctured patch are literal subsets of E4 with inherited
subspace topology. The selected radii are local geometric data, not an H1, Thom,
meridian-isomorphism or global-framing input. No conclusion about H1 of the
ENTIRE chart source or global complement is made.

SOURCE ONLY: native checking, kernel acceptance, independent review and
canonical adoption remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v
open Set Function CategoryTheory
open scoped Manifold ContDiff Topology InnerProductSpace unitInterval ContinuousMap

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle
open Task0304ActualLocalMeridianFunctional
open Task0304ActualSingularRelativePair
open Task0304ActualContractibleRelativeBoundary
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Only actual radii and actual target membership are supplied as data. -/
structure ProductBallData (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane)) (a : Plane) where
  ρ : ℝ
  η : ℝ
  tangent_positive : 0 < ρ
  normal_positive : 0 < η
  target : ∀ v ∈ Metric.ball a ρ, ∀ z ∈ Metric.ball (0 : ℂ) η,
    (v,c.symm z) ∈ E.target

/-- Openness of the actual target gives both radii after the explicit normal
coordinate equivalence. No metric-isometry property of c is assumed. -/
theorem exists_productBallData (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (ha : (a,0) ∈ E.target) :
    Nonempty (ProductBallData c E a) := by
  let F : Plane × ℂ → Plane × Plane := fun q => (q.1,c.symm q.2)
  have hF : Continuous F := continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)
  have hopen : IsOpen (F ⁻¹' E.target) := E.open_target.preimage hF
  have hcenter : (a,(0 : ℂ)) ∈ F ⁻¹' E.target := by
    change (a,c.symm (0 : ℂ)) ∈ E.target
    simpa only [map_zero] using ha
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen (a,0) hcenter
  refine ⟨⟨r,r,hr,hr,?_⟩⟩
  intro v hv z hz
  have hvz : (v,z) ∈ Metric.ball (a,(0 : ℂ)) r := by
    rw [← ball_prod_same]
    exact ⟨hv,hz⟩
  exact hsub hvz

/-- The literal physical patch, including the actual partial-chart source guard. -/
def patchSet (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) : Set SphereChart.E4 :=
  {y | y ∈ E.source ∧ (E y).1 ∈ Metric.ball a D.ρ ∧
    c ((E y).2) ∈ Metric.ball (0 : ℂ) D.η}

abbrev Patch (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) := ↥(patchSet c E a D)

/-- Actual removal of the ORIGINAL K from the physical patch. -/
def puncturedPatchSet (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    Set SphereChart.E4 := patchSet c E a D \ K

abbrev PuncturedPatch (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :=
  ↥(puncturedPatchSet c E K a D)

abbrev ProductBall (a : Plane) (ρ η : ℝ) :=
  ↥(Metric.ball a ρ) × ↥(Metric.ball (0 : ℂ) η)

abbrev PuncturedDisk (η : ℝ) := {z : ℂ // z ∈ Metric.ball (0 : ℂ) η ∧ z ≠ 0}

abbrev PuncturedProductBall (a : Plane) (ρ η : ℝ) :=
  ↥(Metric.ball a ρ) × PuncturedDisk η

/-- This equality makes explicit that the predicate patch is precisely the
actual E.symm-image of the admitted target product. -/
theorem patchSet_eq_actual_inverse_image (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) :
    patchSet c E a D =
      (fun q : Plane × ℂ => E.symm (q.1,c.symm q.2)) ''
        (Metric.ball a D.ρ ×ˢ Metric.ball (0 : ℂ) D.η) := by
  ext y
  constructor
  · intro hy
    refine ⟨((E y).1,c ((E y).2)),⟨hy.2.1,hy.2.2⟩,?_⟩
    simpa only [c.symm_apply_apply,Prod.eta] using E.left_inv hy.1
  · rintro ⟨⟨v,z⟩,⟨hv,hz⟩,rfl⟩
    have ht := D.target v hv z hz
    refine ⟨E.map_target ht,?_⟩
    rw [E.right_inv ht]
    exact ⟨hv,by simpa only [c.apply_symm_apply] using hz⟩

/-- The actual ambient patch is open in E4. -/
theorem patchSet_isOpen (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) : IsOpen (patchSet c E a D) := by
  let B : Set (Plane × Plane) :=
    Metric.ball a D.ρ ×ˢ (c ⁻¹' Metric.ball (0 : ℂ) D.η)
  have hB : IsOpen B := Metric.isOpen_ball.prod
    (Metric.isOpen_ball.preimage c.continuous)
  exact E.continuousOn.isOpen_inter_preimage E.open_source hB

/-- Literal coordinates of the physical ambient patch and their actual inverse. -/
def patchHomeomorph (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) :
    Patch c E a D ≃ₜ ProductBall a D.ρ D.η where
  toFun y := (⟨(E y.val).1,y.property.2.1⟩,
    ⟨c ((E y.val).2),y.property.2.2⟩)
  invFun q := ⟨E.symm (q.1.val,c.symm q.2.val),by
    have ht := D.target q.1.val q.1.property q.2.val q.2.property
    refine ⟨E.map_target ht,?_⟩
    rw [E.right_inv ht]
    exact ⟨q.1.property,by simpa only [c.apply_symm_apply] using q.2.property⟩⟩
  left_inv y := by
    apply Subtype.ext
    simpa only [c.symm_apply_apply,Prod.eta] using E.left_inv y.property.1
  right_inv q := by
    have ht := D.target q.1.val q.1.property q.2.val q.2.property
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (E.right_inv ht)
    · simpa only [c.apply_symm_apply] using
        congrArg (fun z => c z.2) (E.right_inv ht)
  continuous_toFun := by
    have hE := E.continuousOn.comp_continuous continuous_subtype_val
      (fun y : Patch c E a D => y.property.1)
    exact ((continuous_fst.comp hE).subtype_mk _).prodMk
      ((c.continuous.comp (continuous_snd.comp hE)).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply E.symm.continuousOn.comp_continuous
    · exact (continuous_subtype_val.comp continuous_fst).prodMk
        (c.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
    · intro q
      exact D.target q.1.val q.1.property q.2.val q.2.property

/-- Actual punctured coordinates. The whole-K zero-section equivalence is
used to discharge nonzero normal coordinate and physical K-avoidance. -/
def puncturedPatchHomeomorph (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    PuncturedPatch c E K a D ≃ₜ PuncturedProductBall a D.ρ D.η where
  toFun y := (⟨(E y.val).1,y.property.1.2.1⟩,
    ⟨c ((E y.val).2),y.property.1.2.2,by
      intro hz
      apply y.property.2
      apply (hZero y.val y.property.1.1).mpr
      apply c.injective
      simpa only [map_zero] using hz⟩)
  invFun q := ⟨E.symm (q.1.val,c.symm q.2.val),by
    have ht := D.target q.1.val q.1.property q.2.val q.2.property.1
    have hs := E.map_target ht
    refine ⟨⟨hs,?_⟩,?_⟩
    · rw [E.right_inv ht]
      exact ⟨q.1.property,by simpa only [c.apply_symm_apply] using q.2.property.1⟩
    · intro hk
      have hz := (hZero _ hs).mp hk
      rw [E.right_inv ht] at hz
      apply q.2.property.2
      simpa only [c.apply_symm_apply,map_zero] using congrArg c hz⟩
  left_inv y := by
    apply Subtype.ext
    simpa only [c.symm_apply_apply,Prod.eta] using E.left_inv y.property.1.1
  right_inv q := by
    have ht := D.target q.1.val q.1.property q.2.val q.2.property.1
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (E.right_inv ht)
    · simpa only [c.apply_symm_apply] using
        congrArg (fun z => c z.2) (E.right_inv ht)
  continuous_toFun := by
    have hE := E.continuousOn.comp_continuous continuous_subtype_val
      (fun y : PuncturedPatch c E K a D => y.property.1.1)
    exact ((continuous_fst.comp hE).subtype_mk _).prodMk
      ((c.continuous.comp (continuous_snd.comp hE)).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply E.symm.continuousOn.comp_continuous
    · exact (continuous_subtype_val.comp continuous_fst).prodMk
        (c.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
    · intro q
      exact D.target q.1.val q.1.property q.2.val q.2.property.1

/-- The literal inclusion into the existing actual local carrier. -/
def puncturedPatchInclusion (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    C(PuncturedPatch c E K a D,localCarrier E K) :=
  ⟨fun y => ⟨y.val,y.property.1.1,y.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The actual point selected as the centre belongs to the actual patch. -/
theorem patch_center_mem (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) :
    E.symm (a,0) ∈ patchSet c E a D := by
  have ha : a ∈ Metric.ball a D.ρ := Metric.mem_ball_self D.tangent_positive
  have h0 : (0 : ℂ) ∈ Metric.ball 0 D.η := Metric.mem_ball_self D.normal_positive
  have ht := D.target a ha 0 h0
  simp only [map_zero] at ht
  refine ⟨E.map_target ht,?_⟩
  rw [E.right_inv ht]
  exact ⟨ha,by simpa only [map_zero] using h0⟩

/-- Genuine contractibility is transported from the literal product of convex
balls, with both nonemptiness obligations supplied by positive radii. -/
instance patch_contractible (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) : ContractibleSpace (Patch c E a D) := by
  letI : ContractibleSpace ↥(Metric.ball a D.ρ) :=
    (convex_ball a D.ρ).contractibleSpace
      ⟨a,Metric.mem_ball_self D.tangent_positive⟩
  letI : ContractibleSpace ↥(Metric.ball (0 : ℂ) D.η) :=
    (convex_ball (0 : ℂ) D.η).contractibleSpace
      ⟨0,Metric.mem_ball_self D.normal_positive⟩
  exact (patchHomeomorph c E a D).contractibleSpace

abbrev BoundedRadius (η : ℝ) := ↥(Ioo (0 : ℝ) η)

def diskNonzero {η : ℝ} (z : PuncturedDisk η) : NonzeroComplex :=
  ⟨z.val, by simpa only [mem_compl_iff, mem_singleton_iff] using z.property.2⟩

theorem diskNonzero_continuous (η : ℝ) :
    Continuous (@diskNonzero η) := by
  exact continuous_subtype_val.subtype_mk _

/-- Actual bounded polar coordinates, direction and literal norm. -/
def puncturedDiskPolar (η : ℝ) :
    PuncturedDisk η ≃ₜ (Circle × BoundedRadius η) where
  toFun z := (unitDirection (diskNonzero z),
    ⟨‖z.val‖, norm_pos_iff.mpr z.property.2, by simpa only [Metric.mem_ball, dist_zero_right] using z.property.1⟩)
  invFun p := ⟨p.2.val • (p.1 : ℂ), by
    constructor
    · simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property.1,
        Circle.norm_coe, mul_one] using p.2.property.2
    · exact smul_ne_zero p.2.property.1.ne' (Circle.coe_ne_zero p.1)⟩
  left_inv z := by
    apply Subtype.ext
    change ‖z.val‖ • (unitDirection (diskNonzero z) : ℂ) = z.val
    rw [unitDirection_coe]
    simp only [diskNonzero, smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr z.property.2).ne', one_smul]
  right_inv p := by
    apply Prod.ext
    · apply Circle.ext
      change (unitDirection (diskNonzero
        (⟨p.2.val • (p.1 : ℂ), _⟩ : PuncturedDisk η)) : ℂ) = (p.1 : ℂ)
      rw [unitDirection_coe]
      simp only [diskNonzero, norm_smul, Real.norm_eq_abs,
        abs_of_pos p.2.property.1, Circle.norm_coe, mul_one,
        smul_smul, inv_mul_cancel₀ p.2.property.1.ne', one_smul]
    · apply Subtype.ext
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property.1,
        Circle.norm_coe, mul_one]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact unitDirection_continuous.comp (diskNonzero_continuous η)
    · apply Continuous.subtype_mk
      exact continuous_norm.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)

@[simp] theorem puncturedDiskPolar_fst (η : ℝ) (z : PuncturedDisk η) :
    (puncturedDiskPolar η z).1 = unitDirection (diskNonzero z) := rfl

@[simp] theorem puncturedDiskPolar_symm_val (η : ℝ)
    (z : Circle) (r : BoundedRadius η) :
    ((puncturedDiskPolar η).symm (z,r)).val = r.val • (z : ℂ) := rfl

section Tangent
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

abbrev TangentBall (a : T) (ρ : ℝ) := ↥(Metric.ball a ρ)
abbrev PolarProduct (a : T) (ρ η : ℝ) :=
  TangentBall a ρ × (Circle × BoundedRadius η)

def middleRadius (η : ℝ) (hη : 0 < η) : BoundedRadius η :=
  ⟨η / 2, by constructor <;> linarith⟩

def polarProjection (a : T) (ρ η : ℝ) :
    C(PolarProduct a ρ η, Circle) :=
  ⟨fun p => p.2.1, continuous_fst.comp continuous_snd⟩

def polarSection (a : T) (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η) :
    C(Circle, PolarProduct a ρ η) :=
  ⟨fun z => (⟨a, Metric.mem_ball_self hρ⟩,(z,middleRadius η hη)),
    continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩

/-- Convex tangent contraction and radius interpolation within the ACTUAL
open ball and bounded positive interval, with the circle coordinate fixed. -/
def polarDeformation (a : T) (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (tp : unitInterval × PolarProduct a ρ η) : PolarProduct a ρ η :=
  (⟨(1 - (tp.1 : ℝ)) • tp.2.1.val + (tp.1 : ℝ) • a, by
    exact (convex_ball a ρ) tp.2.1.property (Metric.mem_ball_self hρ)
      (sub_nonneg.mpr tp.1.property.2) tp.1.property.1 (by ring)⟩,
   (tp.2.2.1,
    ⟨(1 - (tp.1 : ℝ)) * tp.2.2.2.val + (tp.1 : ℝ) * (η / 2), by
      exact (convex_Ioo (𝕜 := ℝ) (0 : ℝ) η) tp.2.2.2.property
        (middleRadius η hη).property (sub_nonneg.mpr tp.1.property.2)
        tp.1.property.1 (by ring)⟩))

def polarDeformationHomotopy (a : T) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) :
    (ContinuousMap.id (PolarProduct a ρ η)).Homotopy
      ((polarSection a ρ η hρ hη).comp (polarProjection a ρ η)) where
  toFun := polarDeformation a ρ η hρ hη
  continuous_toFun := by
    have ht : Continuous (fun tp : unitInterval × PolarProduct a ρ η =>
        (tp.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_const.sub ht).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
        (ht.smul continuous_const)
    · apply Continuous.prodMk
      · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
      · apply Continuous.subtype_mk
        have hr : Continuous (fun tp : unitInterval × PolarProduct a ρ η =>
            tp.2.2.2.val) := continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
        exact ((continuous_const.sub ht).mul hr).add (ht.mul continuous_const)
  map_zero_left p := by
    apply Prod.ext
    · apply Subtype.ext
      simp [polarDeformation]
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [polarDeformation]
  map_one_left p := by
    apply Prod.ext
    · apply Subtype.ext
      simp [polarDeformation, polarSection]
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [polarDeformation, polarSection, middleRadius]

def polarProductCircleEquiv (a : T) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) :
    ContinuousMap.HomotopyEquiv (PolarProduct a ρ η) Circle where
  toFun := polarProjection a ρ η
  invFun := polarSection a ρ η hρ hη
  left_inv := ⟨(polarDeformationHomotopy a ρ η hρ hη).symm⟩
  right_inv := by
    have he : (polarProjection a ρ η).comp (polarSection a ρ η hρ hη) =
        ContinuousMap.id Circle := rfl
    rw [he]

/-- A genuine homotopy equivalence for the literal ball × punctured disk.
Its forward map is unitDirection of the second coordinate and inverse is
z ↦ (a,(η/2)•z), by the definitions above. -/
def productBallCircleEquiv (a : T) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) :
    ContinuousMap.HomotopyEquiv (TangentBall a ρ × PuncturedDisk η) Circle :=
  ((Homeomorph.refl (TangentBall a ρ)).prodCongr
    (puncturedDiskPolar η)).toHomotopyEquiv.trans
      (polarProductCircleEquiv a ρ η hρ hη)

end Tangent


private def actualCircleDown : C(ULift.{u} Circle, Circle) :=
  ⟨ULift.down, continuous_uliftDown⟩

private def actualCircleUp : C(Circle, ULift.{u} Circle) :=
  ⟨ULift.up, continuous_uliftUp⟩

/-- Both maps are literally the actual ULift maps on actual loop classes. -/
private def actualCirclePi1DownEquiv :
    FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
      FundamentalGroup Circle (1 : Circle) :=
  { FundamentalGroup.mapOfEq actualCircleDown rfl with
    invFun := FundamentalGroup.mapOfEq actualCircleUp rfl
    left_inv := by
      intro p
      change FundamentalGroup.mapOfEq actualCircleUp rfl
        (FundamentalGroup.mapOfEq actualCircleDown rfl p) = p
      rcases Path.Homotopic.Quotient.mk_surjective p with ⟨γ,rfl⟩
      simp only [FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      change (⟦(γ.map continuous_uliftDown).map continuous_uliftUp⟧ :
        Path.Homotopic.Quotient (ULift.up (1 : Circle))
          (ULift.up (1 : Circle))) = ⟦γ⟧
      congr 1
    right_inv := by
      intro p
      change FundamentalGroup.mapOfEq actualCircleDown rfl
        (FundamentalGroup.mapOfEq actualCircleUp rfl p) = p
      rcases Path.Homotopic.Quotient.mk_surjective p with ⟨γ,rfl⟩
      simp only [FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      change (⟦(γ.map continuous_uliftUp).map continuous_uliftDown⟧ :
        Path.Homotopic.Quotient (1 : Circle) 1) = ⟦γ⟧
      congr 1 }

private def actualCirclePi1Integer :
    FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
      Multiplicative ℤ :=
  actualCirclePi1DownEquiv.trans circlePi1EquivInt

/-- No replacement of the original source group structure is needed. The actual
commutator quotient of a group isomorphic to a commutative group has the actual
lift of that isomorphism as a bijection. -/
private theorem actualAbelianLift_bijective
    {G : Type u} [Group G] {A : Type v} [CommGroup A] (e : G ≃* A) :
    Function.Bijective (Abelianization.lift e.toMonoidHom) := by
  let eab : Abelianization G ≃* A :=
    e.abelianizationCongr.trans (Abelianization.equivOfComm (H := A)).symm
  have he : (Abelianization.lift e.toMonoidHom : Abelianization G → A) = eab := by
    funext z
    exact QuotientGroup.induction_on z (fun g => rfl)
  rw [he]
  exact eab.bijective

/-- The exported parent's exact functional is bijective; its private definitions
are only unfolded definitionally. There is no assumed H1 or cyclicity input. -/
theorem liftedCircleFunctional_bijective :
    Function.Bijective
      (liftedCircleFunctional : H1Z (ULift.{u} Circle) →ₗ[ℤ] ℤ) := by
  letI : PathConnectedSpace (ULift.{u} Circle) :=
    (Homeomorph.ulift (X := Circle)).symm.pathConnectedSpace
  have hb : Function.Bijective
      (Abelianization.lift (actualCirclePi1Integer :
        FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
          Multiplicative ℤ).toMonoidHom) :=
    actualAbelianLift_bijective actualCirclePi1Integer
  have hbTag : Function.Bijective
      (Abelianization.lift (actualCirclePi1Integer :
        FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
          Multiplicative ℤ).toMonoidHom).toAdditiveLeft := hb
  change Function.Bijective (fun x =>
    (Abelianization.lift (actualCirclePi1Integer :
      FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
        Multiplicative ℤ).toMonoidHom).toAdditiveLeft
      ((degreeOneHurewiczZ (ULift.up (1 : Circle) : ULift.{u} Circle)).symm x))
  exact hbTag.comp
    (degreeOneHurewiczZ (ULift.up (1 : Circle) : ULift.{u} Circle)).symm.bijective





/-- The genuine equivalence of the ACTUAL punctured E4 patch to Circle. -/
def puncturedPatchCircleHomotopyEquiv (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    ContinuousMap.HomotopyEquiv (PuncturedPatch c E K a D) Circle :=
  (puncturedPatchHomeomorph c E K hZero a D).toHomotopyEquiv.trans
    (productBallCircleEquiv a D.ρ D.η D.tangent_positive D.normal_positive)

/-- Inverse circle points are the literal physical positive normal circle. -/
theorem puncturedPatchCircle_inverse_val (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) (z : Circle) :
    ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun z).val =
      E.symm (a,c.symm ((D.η / 2) • (z : ℂ))) := rfl

/-- Every universe is handled by literal ULift homeomorphisms. -/
def liftedPuncturedPatchCircleHomotopyEquiv (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    ContinuousMap.HomotopyEquiv (ULift.{u} (PuncturedPatch c E K a D))
      (ULift.{u} Circle) :=
  ((Homeomorph.ulift (X := PuncturedPatch c E K a D)).toHomotopyEquiv.trans
    (puncturedPatchCircleHomotopyEquiv c E K hZero a D)).trans
      (Homeomorph.ulift (X := Circle)).symm.toHomotopyEquiv

/-- Literal ULift of the physical inclusion, with the actual inherited spaces. -/
def liftedPuncturedPatchInclusion (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    C(ULift.{u} (PuncturedPatch c E K a D), ULift.{u} (localCarrier E K)) :=
  ⟨fun y => ULift.up (puncturedPatchInclusion c E K a D y.down),
    continuous_uliftUp.comp
      ((puncturedPatchInclusion c E K a D).continuous.comp continuous_uliftDown)⟩

/-- Its forward map is exactly the EXISTING local direction after inclusion. -/
theorem liftedPuncturedPatch_direction_eq (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D).toFun =
      (liftedLocalDirection c E K hZero).comp
        (liftedPuncturedPatchInclusion c E K a D) := by
  apply ContinuousMap.ext
  intro y
  rfl

/-- The ORIGINAL integral local functional restricted along the literal
punctured-patch inclusion. No replacement functional is introduced. -/
def restrictedMeridianFunctional (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    H1Z (ULift.{u} (PuncturedPatch c E K a D)) →ₗ[ℤ] ℤ :=
  (localMeridianFunctional c E K hZero).comp
    ((H1ZFunctor.{u}).map (TopCat.ofHom
      (liftedPuncturedPatchInclusion c E K a D))).hom

/-- Actual H1 functoriality identifies the restriction with the original
circle functional after the genuine actual homotopy equivalence. -/
theorem restrictedMeridianFunctional_eq (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    restrictedMeridianFunctional c E K hZero a D =
      liftedCircleFunctional.comp
        (homotopyEquivHnZLinearEquiv 1
          (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D)).toLinearMap := by
  unfold restrictedMeridianFunctional localMeridianFunctional
  rw [LinearMap.comp_assoc]
  change liftedCircleFunctional.comp
      (((H1ZFunctor).map (TopCat.ofHom
        (liftedPuncturedPatchInclusion c E K a D)) ≫
        (H1ZFunctor).map (TopCat.ofHom
          (liftedLocalDirection c E K hZero))).hom) = _
  rw [← Functor.map_comp]
  change liftedCircleFunctional.comp
    (((H1ZFunctor).map (TopCat.ofHom
      ((liftedLocalDirection c E K hZero).comp
        (liftedPuncturedPatchInclusion c E K a D)))).hom) = _
  rw [← liftedPuncturedPatch_direction_eq c E K hZero a D]
  rfl

/-- Genuine cyclicity of the ENTIRE punctured PRODUCT BALL H1, with the
existing evaluation as the actual bijection. No whole-chart cyclicity input. -/
theorem restrictedMeridianFunctional_bijective (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    Function.Bijective (restrictedMeridianFunctional c E K hZero a D :
      H1Z (ULift.{u} (PuncturedPatch c E K a D)) →ₗ[ℤ] ℤ) := by
  rw [restrictedMeridianFunctional_eq]
  exact liftedCircleFunctional_bijective.comp
    (homotopyEquivHnZLinearEquiv 1
      (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D)).bijective

/-- The original restricted functional, now with its inverse proved to exist. -/
def restrictedMeridianLinearEquiv (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    H1Z (ULift.{u} (PuncturedPatch c E K a D)) ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective (restrictedMeridianFunctional c E K hZero a D)
    (restrictedMeridianFunctional_bijective c E K hZero a D)

/-- Radius/domain fields are discharged from the ACTUAL selected product ball. -/
def productBallLocalCircleData (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) : LocalCircleData c E K a where
  r := D.η / 2
  radius_positive := by linarith [D.normal_positive]
  target := by
    intro z
    apply D.target a (Metric.mem_ball_self D.tangent_positive)
      ((D.η / 2) • (z : ℂ))
    simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by linarith [D.normal_positive] : 0 < D.η / 2),
      Circle.norm_coe,mul_one]
    linarith [D.normal_positive]
  continuous := by
    exact continuous_subtype_val.comp
      (puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun.continuous
  source_and_avoidance := by
    intro z
    exact ⟨((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun z).property.1.1,
      ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun z).property.2⟩

/-- The literal lifted physical positive circle within the actual patch. -/
def liftedPatchPositiveLoop (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    Path (ULift.up ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1) :
      ULift.{u} (PuncturedPatch c E K a D))
      (ULift.up ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1)) :=
  (positiveLoop.map
    (puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun.continuous).map
      (continuous_uliftUp (X := PuncturedPatch c E K a D))

/-- The existing functional evaluates that actual physical positive circle +1. -/
theorem restrictedMeridianFunctional_positive (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    restrictedMeridianFunctional c E K hZero a D
      (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D)) = 1 := by
  unfold restrictedMeridianFunctional
  rw [LinearMap.comp_apply,loopClassZ_map]
  change localMeridianFunctional c E K hZero
    (loopClassZ (liftedLocalPhysicalPositiveLoop c E K a
      (productBallLocalCircleData c E K hZero a D))) = 1
  exact localMeridianFunctional_positive c E K hZero a
    (productBallLocalCircleData c E K hZero a D)

/-- The ACTUAL punctured subset inside the ACTUAL lifted ambient patch. -/
def liftedPatchPunctureSet (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    Set (ULift.{u} (Patch c E a D)) := {x | x.down.val ∉ K}

/-- Literal subtype flattening; both sides retain inherited actual topologies. -/
def liftedPatchPunctureHomeomorph (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    ↥(liftedPatchPunctureSet.{u} c E K a D) ≃ₜ
      ULift.{u} (PuncturedPatch c E K a D) where
  toFun x := ULift.up ⟨x.val.down.val,x.val.down.property,x.property⟩
  invFun x := ⟨ULift.up ⟨x.down.val,x.down.property.1⟩,x.down.property.2⟩
  left_inv x := by cases x with | mk x hx => cases x; rfl
  right_inv x := by cases x with | up x => cases x; rfl
  continuous_toFun := continuous_uliftUp.comp
    ((continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _

instance liftedPatch_contractible (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c E a) :
    ContractibleSpace (ULift.{u} (Patch c E a D)) :=
  (Homeomorph.ulift (X := Patch c E a D)).contractibleSpace

/-- The unchanged canonical standard-relative delta, followed by literal
subtype flattening, is an actual integral linear equivalence. -/
def patchRelativeBoundaryLinearEquiv (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c E a) :
    actualRelativeH2Z (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D) ≃ₗ[ℤ]
      H1Z (ULift.{u} (PuncturedPatch c E K a D)) :=
  (LinearEquiv.ofBijective
    (actualRelativeBoundaryZ (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D)).hom
    (actual_relative_boundary_bijective_of_contractible
      (ULift.{u} (Patch c E a D)) (liftedPatchPunctureSet.{u} c E K a D))).trans
    (((H1ZFunctor.{u}).mapIso (TopCat.isoOfHomeo
      (X := TopCat.of ↥(liftedPatchPunctureSet.{u} c E K a D))
      (Y := TopCat.of (ULift.{u} (PuncturedPatch c E K a D)))
      (liftedPatchPunctureHomeomorph.{u} c E K a D))).toLinearEquiv)

/-- Actual local relative H2 with ORIGINAL integerCoefficient.u. Its forward
map is canonical delta, actual flattening/inclusion, and the EXISTING local µ. -/
def patchRelativeMeridianLinearEquiv (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    actualRelativeH2Z (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D) ≃ₗ[ℤ] ℤ :=
  (patchRelativeBoundaryLinearEquiv.{u} c E K a D).trans
    (restrictedMeridianLinearEquiv.{u} c E K hZero a D)

/-- Exact forward map; this pins the canonical pair and the actual comparison. -/
theorem patchRelativeMeridianLinearEquiv_forward (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    (patchRelativeMeridianLinearEquiv.{u} c E K hZero a D).toLinearMap =
      (restrictedMeridianFunctional.{u} c E K hZero a D).comp
        (((H1ZFunctor.{u}).map (TopCat.ofHom
          (liftedPatchPunctureHomeomorph.{u} c E K a D).toContinuousMap)).hom.comp
          (actualRelativeBoundaryZ (ULift.{u} (Patch c E a D))
            (liftedPatchPunctureSet.{u} c E K a D)).hom) := rfl

/-- This is the UNIQUE canonical-delta preimage of the actual positive-circle
class, not an asserted geometric disk fundamental class. -/
def relativePositiveBoundaryClass (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    actualRelativeH2Z (ULift.{u} (Patch c E a D))
      (liftedPatchPunctureSet.{u} c E K a D) :=
  (patchRelativeBoundaryLinearEquiv.{u} c E K a D).symm
    (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))

/-- Normalization follows from the actual physical positive-circle boundary. -/
theorem patchRelativeMeridian_positive (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    patchRelativeMeridianLinearEquiv.{u} c E K hZero a D
      (relativePositiveBoundaryClass.{u} c E K hZero a D) = 1 := by
  change restrictedMeridianLinearEquiv c E K hZero a D
    ((patchRelativeBoundaryLinearEquiv c E K a D)
      ((patchRelativeBoundaryLinearEquiv c E K a D).symm
        (loopClassZ (liftedPatchPositiveLoop c E K hZero a D)))) = 1
  rw [LinearEquiv.apply_symm_apply]
  exact restrictedMeridianFunctional_positive c E K hZero a D




/-- All original m/hm/h2, every broad witness w and every SAME packet P are
retained. The accepted actual SAME-positive chart family supplies the actual
K-zero condition and centre; target openness supplies every radius. The
conclusion is exclusively a local product-ball calculation. -/
theorem ball_safe_packet_actual_product_ball_meridian_isos
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
        ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
          (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
          C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
          (∀ d1 ∈ C, ∀ d2 ∈ C,
            ∀ y ∈ (d1.symm.trans d2).source,
              0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
          ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
            (∀ (p q : P.Sigma) (x : SphereChart.E4),
              x ∈ P.K → x ∈ (A p).E.source → x ∈ (A q).E.source →
              let a := ((A p).E x).1
              let f : Plane → Plane := fun z => ((A q).E ((A p).E.symm (a,z))).2
              0 < LinearMap.det (fderiv ℝ f 0).toLinearMap ∧ f 0 = 0 ∧
                ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
                  (∀ z ∈ V, (a,z) ∈ (A p).E.target ∧
                    (A p).E.symm (a,z) ∈ (A q).E.source) ∧
                  ContDiffOn ℝ ∞ f V) ∧
            ∀ p : P.Sigma,
              ∃ hZero : ∀ y ∈ (A p).E.source,
                  y ∈ P.K ↔ ((A p).E y).2 = 0,
                ∃ D : ProductBallData c (A p).E 0,
                  P.iSigma p ∈ patchSet c (A p).E 0 D ∧
                  IsOpen (patchSet c (A p).E 0 D) ∧
                  Function.Bijective
                    (restrictedMeridianFunctional.{u} c (A p).E P.K hZero 0 D) ∧
                  restrictedMeridianFunctional.{u} c (A p).E P.K hZero 0 D
                    (loopClassZ (liftedPatchPositiveLoop.{u}
                      c (A p).E P.K hZero 0 D)) = 1 ∧
                  ∃ J : actualRelativeH2Z
                      (ULift.{u} (Patch c (A p).E 0 D))
                      (liftedPatchPunctureSet.{u} c (A p).E P.K 0 D) ≃ₗ[ℤ] ℤ,
                    J.toLinearMap =
                      (restrictedMeridianFunctional.{u} c (A p).E P.K hZero 0 D).comp
                        (((H1ZFunctor.{u}).map (TopCat.ofHom
                          (liftedPatchPunctureHomeomorph.{u}
                            c (A p).E P.K 0 D).toContinuousMap)).hom.comp
                          (actualRelativeBoundaryZ
                            (ULift.{u} (Patch c (A p).E 0 D))
                            (liftedPatchPunctureSet.{u} c (A p).E P.K 0 D)).hom) ∧
                    J (relativePositiveBoundaryClass.{u}
                      c (A p).E P.K hZero 0 D) = 1 := by
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hTransitions⟩ :=
    ball_safe_packet_actual_positive_normal_transitions e m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hTransitions,?_⟩
  intro p
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  have hZero : ∀ y ∈ (A p).E.source,
      y ∈ P.K ↔ ((A p).E y).2 = 0 := by
    intro y hy
    simpa only [hRange] using (A p).whole_zero y hy
  have hTarget : (0,0) ∈ (A p).E.target := by
    rw [← (A p).center]
    exact (A p).E.map_source (A p).ambient_source
  obtain ⟨D⟩ := exists_productBallData c (A p).E 0 hTarget
  have hInv : (A p).E.symm (0,0) = P.iSigma p := by
    rw [← (A p).center]
    exact (A p).E.left_inv (A p).ambient_source
  have hCenter : P.iSigma p ∈ patchSet c (A p).E 0 D := by
    simpa only [hInv] using patch_center_mem c (A p).E 0 D
  exact ⟨hZero,D,hCenter,patchSet_isOpen c (A p).E 0 D,
    restrictedMeridianFunctional_bijective c (A p).E P.K hZero 0 D,
    restrictedMeridianFunctional_positive c (A p).E P.K hZero 0 D,
    patchRelativeMeridianLinearEquiv c (A p).E P.K hZero 0 D,
    patchRelativeMeridianLinearEquiv_forward c (A p).E P.K hZero 0 D,
    patchRelativeMeridian_positive c (A p).E P.K hZero 0 D⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso

