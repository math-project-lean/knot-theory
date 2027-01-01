import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNormalIsometry
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalPhaseCircle

/-! A base-dependent rotation of the literal native normal plane is a
partial diffeomorphism on every invariant open neighbourhood. The inverse is
the literal inverse rotation, with longitude and original end time fixed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryBaseRotationDiffeomorph
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open BoundaryNativeEndFullChart BoundaryActualNormalIsometry BoundaryLocalRootLift
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

def basePoint (p : fullEndSource) : normalBase := (p.1.1,p.2)

theorem basePoint_smooth : ContMDiff fullEndModel normalBaseModel ∞ basePoint :=
  (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd

def baseRotation (q : normalBase → Circle) (p : fullEndSource) : fullEndSource :=
  ((p.1.1,normalRotation (q (basePoint p)) p.1.2),p.2)

@[simp] theorem basePoint_baseRotation (q : normalBase → Circle) (p : fullEndSource) :
    basePoint (baseRotation q p) = basePoint p := rfl

@[simp] theorem baseRotation_time (q : normalBase → Circle) (p : fullEndSource) :
    (baseRotation q p).2 = p.2 := rfl

@[simp] theorem baseRotation_norm (q : normalBase → Circle) (p : fullEndSource) :
    ‖(baseRotation q p).1.2‖ = ‖p.1.2‖ := normalRotation_norm _ _

theorem baseRotation_leftInverse (q : normalBase → Circle) (p : fullEndSource) :
    baseRotation (fun b => (q b)⁻¹) (baseRotation q p) = p := by
  change ((p.1.1,normalRotation (q (basePoint p))⁻¹
    (normalRotation (q (basePoint p)) p.1.2)),p.2) = p
  rw [← normalRotation_mul, inv_mul_cancel, normalRotation_one]

theorem baseRotation_rightInverse (q : normalBase → Circle) (p : fullEndSource) :
    baseRotation q (baseRotation (fun b => (q b)⁻¹) p) = p := by
  change ((p.1.1,normalRotation (q (basePoint p))
    (normalRotation (q (basePoint p))⁻¹ p.1.2)),p.2) = p
  rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]

theorem baseRotation_axis (q : normalBase → Circle) (b : normalBase) :
    baseRotation q (axisBasePoint b) = axisBasePoint b := by
  simp only [baseRotation,axisBasePoint,map_zero]

theorem baseRotation_smoothAt (q : normalBase → Circle) (p : fullEndSource)
    (hq : ContMDiffAt normalBaseModel (𝓡 1) ∞ q (basePoint p)) :
    ContMDiffAt fullEndModel fullEndModel ∞ (baseRotation q) p := by
  have hc := hq.comp p basePoint_smooth.contMDiffAt
  have hz : ContMDiffAt fullEndModel 𝓘(ℝ,E2) ∞
      (fun x : fullEndSource => x.1.2) p :=
    (contMDiff_snd.comp contMDiff_fst).contMDiffAt
  have hr := normalRotation_contMDiff.contMDiffAt.comp p (hc.prodMk hz)
  have hl : ContMDiffAt fullEndModel (𝓡 1) ∞
      (fun x : fullEndSource => x.1.1) p :=
    (contMDiff_fst.comp contMDiff_fst).contMDiffAt
  exact (hl.prodMk hr).prodMk contMDiffAt_snd

theorem inversePhase_smoothAt (q : normalBase → Circle) (b : normalBase)
    (hq : ContMDiffAt normalBaseModel (𝓡 1) ∞ q b) :
    ContMDiffAt normalBaseModel (𝓡 1) ∞ (fun a => (q a)⁻¹) b := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
    contMDiff_coe_sphere
  apply BoundaryNormalPhaseCircle.circle_contMDiffAt_of_coe normalBaseModel _ b
  have h := Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp b (hcoe.contMDiffAt.comp b hq)
  convert h using 1
  funext a
  simp only [Function.comp_apply,Circle.coe_inv_eq_conj,Complex.conjCLE_apply]

/-- A local geometric change only. Its open domain and smooth coefficient
are supplied by the already-derived actual normal form in its application. -/
def partialDiffeomorph (q : normalBase → Circle) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hWrot : ∀ p ∈ W, ∀ c : Circle, ((p.1.1,normalRotation c p.1.2),p.2) ∈ W)
    (hq : ∀ p ∈ W, ContMDiffAt normalBaseModel (𝓡 1) ∞ q (basePoint p)) :
    PartialDiffeomorph fullEndModel fullEndModel fullEndSource fullEndSource ∞ where
  toPartialEquiv :=
    { toFun := baseRotation q
      invFun := baseRotation (fun b => (q b)⁻¹)
      source := W
      target := W
      map_source' := fun p hp => hWrot p hp (q (basePoint p))
      map_target' := fun p hp => hWrot p hp (q (basePoint p))⁻¹
      left_inv' := fun p _ => baseRotation_leftInverse q p
      right_inv' := fun p _ => baseRotation_rightInverse q p }
  open_source := hW
  open_target := hW
  contMDiffOn_toFun := fun p hp => (baseRotation_smoothAt q p (hq p hp)).contMDiffWithinAt
  contMDiffOn_invFun := fun p hp =>
    (baseRotation_smoothAt (fun b => (q b)⁻¹) p
      (inversePhase_smoothAt q (basePoint p) (hq p hp))).contMDiffWithinAt

@[simp] theorem partialDiffeomorph_apply (q : normalBase → Circle) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hWrot : ∀ p ∈ W, ∀ c : Circle, ((p.1.1,normalRotation c p.1.2),p.2) ∈ W)
    (hq : ∀ p ∈ W, ContMDiffAt normalBaseModel (𝓡 1) ∞ q (basePoint p))
    (p : fullEndSource) : partialDiffeomorph q W hW hWrot hq p = baseRotation q p := rfl

@[simp] theorem partialDiffeomorph_symm_apply (q : normalBase → Circle) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hWrot : ∀ p ∈ W, ∀ c : Circle, ((p.1.1,normalRotation c p.1.2),p.2) ∈ W)
    (hq : ∀ p ∈ W, ContMDiffAt normalBaseModel (𝓡 1) ∞ q (basePoint p))
    (p : fullEndSource) :
    (partialDiffeomorph q W hW hWrot hq).symm p = baseRotation (fun b => (q b)⁻¹) p := rfl

#print axioms partialDiffeomorph

end KnotHolonomy.ContractRevision20261125.P003.BoundaryBaseRotationDiffeomorph
