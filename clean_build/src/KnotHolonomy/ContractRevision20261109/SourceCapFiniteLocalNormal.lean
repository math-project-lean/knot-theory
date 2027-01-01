import KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair

/-! The local B-minus-A pair for the actual two finite representatives.
The two radii, original interior loops and all four signed body pairs are
supplied from x,d. No separation, local degree or intersection value is
an added input to this actual caller. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalNormal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularSphereClass SourceCapFiniteRepresentativeLocation
open SourceCapSmallRadialBody SourceCapSmallConePair SourceCircleRadialCone
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capIntersectionAmplitude : ℝ := capAngularBoxWidth x d/4

theorem capIntersectionAmplitude_pos : 0<capIntersectionAmplitude x d :=
  div_pos (capAngularBoxWidth_pos x d) (by norm_num)

theorem capIntersectionAmplitude_bound : capIntersectionAmplitude x d≤capAngularBoxWidth x d := by
  have h:=capAngularBoxWidth_pos x d
  unfold capIntersectionAmplitude
  linarith

theorem capIntersectionDouble_pos : 0<2*capIntersectionAmplitude x d :=
  mul_pos (by norm_num) (capIntersectionAmplitude_pos x d)

theorem capIntersectionDouble_bound : 2*capIntersectionAmplitude x d≤capAngularBoxWidth x d := by
  have h:=capAngularBoxWidth_pos x d
  unfold capIntersectionAmplitude
  linarith

theorem capIntersectionAmplitudes_ne : capIntersectionAmplitude x d≠2*capIntersectionAmplitude x d := by
  have h:=capIntersectionAmplitude_pos x d
  linarith

def capOriginalInteriorCircle {p : CapSurface x} (γ : Path p p) : C(Circle,CapSurface x) where
  toFun z:=(capInteriorCoreCircle x d γ z).val
  continuous_toFun:=continuous_subtype_val.comp (capInteriorCoreCircle x d γ).continuous

theorem capOriginalInteriorCircle_value {p : CapSurface x} (γ : Path p p) (c : Circle) :
    capOriginalInteriorCircle x d γ c=(capInteriorCoreCircle x d γ c).val := rfl

def capActualSmallDifference {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) : C(ℂ × ℂ,E4) :=
  capSmallConeDifference x d
    (capFiniteBodyOffset (capIntersectionAmplitude x d) positive)
    (capFiniteBodyOffset (2*capIntersectionAmplitude x d) other)
    (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)

theorem capActualSmallDifference_zero_iff {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) (z : ℂ × ℂ) :
    capActualSmallDifference x d γ η positive other z=0 ↔ z=0 :=
  capSmallConeDifference_zero_iff x d _ _
    (capFiniteBodyOffset_ribbon x d _ (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) positive)
    (capFiniteBodyOffset_ribbon x d _ (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) other)
    (capFiniteBodyOffset_ne _ _ (capIntersectionAmplitude_pos x d)
      (capIntersectionDouble_pos x d) (capIntersectionAmplitudes_ne x d) positive other) _ _ z

def capActualSmallDifferencePair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) : coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (capActualSmallDifference x d γ η positive other)) (by
    intro z hz
    change z≠0 at hz
    change capActualSmallDifference x d γ η positive other z≠0
    exact fun he=>hz ((capActualSmallDifference_zero_iff x d γ η positive other z).mp he))

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

theorem capSmallAngularDisk_finite_body (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    {p : CapSurface x} (γ : Path p p) (positive : Bool) (t : I) (c : Circle) :
    capSmallAngularDisk x d n (capFiniteBodyIndex x d n e positive)
      (capFiniteBodyOffset a positive) (capOriginalInteriorCircle x d γ) (polarDiskPoint t c)=
    capFiniteBodyPoint x d n a ha haw e positive (capInteriorCoreCircle x d γ c)
      (smallBodyTime x d ((capInteriorCoreCircle x d γ c).val,t)) := by
  rw [capSmallAngularDisk_original x d n _ _
    (capFiniteBodyOffset_ribbon x d a ha haw positive)]
  rfl

/-- This is the actual diagonal normal coordinate on the SAME original
small bodies. Distinct sheet indices remain distinct elsewhere; this
identity does not identify their origin charts. -/
theorem capActualSmallDifference_readback (f : CapSlitCoverFiber x d n)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) (t u : I) (z w : Circle) :
    capActualSmallDifference x d γ η positive other
      ((polarDiskPoint t z).val,(polarDiskPoint u w).val)=
    (capBranchedProjection x d n
      (capFiniteBodyPoint x d n _ (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d)
        f other (capInteriorCoreCircle x d η w)
          (smallBodyTime x d ((capInteriorCoreCircle x d η w).val,u)))).val-
    (capBranchedProjection x d n
      (capFiniteBodyPoint x d n _ (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d)
        e positive (capInteriorCoreCircle x d γ z)
          (smallBodyTime x d ((capInteriorCoreCircle x d γ z).val,t)))).val := by
  rw [←capSmallAngularDisk_finite_body x d n e _ (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) γ positive t z,
    ←capSmallAngularDisk_finite_body x d n f _ (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) η other u w,
    capSmallAngularDisk_projection,capSmallAngularDisk_projection]
  change (1/4:ℝ)•(circleRadialCone _ (polarDiskPoint u w).val-
    circleRadialCone _ (polarDiskPoint t z).val)=_
  exact smul_sub _ _ _

#print axioms capActualSmallDifferencePair
#print axioms capSmallAngularDisk_finite_body
#print axioms capActualSmallDifference_readback
end KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalNormal
