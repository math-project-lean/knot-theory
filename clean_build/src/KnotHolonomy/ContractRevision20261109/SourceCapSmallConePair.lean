import KnotHolonomy.ContractRevision20261109.SourceCircleRadialCone
import KnotHolonomy.ContractRevision20261109.SourceCapSmallRadialBody

/-! Actual angular loops of the SAME SOURCE cap give literal disk cones
inside each original origin sheet. Their B-minus-A normal difference is an
actual punctured-pair map. The no-zero premise is proved from the original
global ribbon, before any relative degree or intersection pairing is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapOriginBall SourceCapSmallRadialBody SourceCircleRadialCone
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapAngularBodyShrink

abbrev ComplexUnitDisk := closedBall (0:ℂ) 1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularSphereLoop (b : ℝ) (L : C(Circle,CapSurface x)) : C(Circle,S3) where
  toFun c:=curtainNormalRibbon x d (L c,b)
  continuous_toFun:=(curtainNormalRibbon_smooth x d).continuous.comp
    (L.continuous.prodMk continuous_const)

theorem capAngularSphereLoops_disjoint (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hbc : b≠c) (L K : C(Circle,CapSurface x)) (z w : Circle) :
    capAngularSphereLoop x d b L z≠capAngularSphereLoop x d c K w := by
  intro he
  have hp:(L z,b)=(K w,c):=curtainNormalRibbon_injOn_closed x d hb hc he
  exact hbc (congrArg Prod.snd hp)

def smallAngularDisk (b : ℝ) (L : C(Circle,CapSurface x)) : C(ComplexUnitDisk,OriginBall) where
  toFun z:=⟨(1/4:ℝ)•circleRadialCone (capAngularSphereLoop x d b L) z.val,by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/4:ℝ)),circleRadialCone_norm]
    have hz:‖z.val‖≤1:=mem_closedBall_zero_iff.mp z.property
    linarith⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact (continuous_const : Continuous (fun _:ComplexUnitDisk=>(1/4:ℝ))).smul
      ((circleRadialCone_continuous (capAngularSphereLoop x d b L)).comp continuous_subtype_val)

def polarDiskPoint (t : I) (c : Circle) : ComplexUnitDisk :=
  ⟨((t:ℝ):ℂ)*(c:ℂ),by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg t.property.1,Circle.norm_coe,mul_one]
    exact t.property.2⟩

theorem smallAngularDisk_polar (b : ℝ) (L : C(Circle,CapSurface x)) (t : I) (c : Circle) :
    smallAngularDisk x d b L (polarDiskPoint t c)=smallAngularCone x d b (L c,t) := by
  apply Subtype.ext
  change (1/4:ℝ)•circleRadialCone (capAngularSphereLoop x d b L) (((t:ℝ):ℂ)*(c:ℂ))=
    ((t:ℝ)/4)•curtainRibbonAmbient x d (L c,b)
  rw [circleRadialCone_scaled _ _ t.property.1 c,smul_smul]
  congr 1
  ring

theorem smallAngularDisk_boundary (b : ℝ) (L : C(Circle,CapSurface x)) (c : Circle) :
    smallAngularDisk x d b L (polarDiskPoint 1 c)=
      originSmallSphere (capAngularSphereLoop x d b L c) := by
  rw [smallAngularDisk_polar,smallAngularCone_boundary]
  rfl

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def capSmallAngularDisk (b : ℝ) (L : C(Circle,CapSurface x)) :
    C(ComplexUnitDisk,CapFilledCarrier x d n) :=
  (originBallSheet x d n e).comp (smallAngularDisk x d b L)

theorem capSmallAngularDisk_projection (b : ℝ) (L : C(Circle,CapSurface x)) (z : ComplexUnitDisk) :
    (capBranchedProjection x d n (capSmallAngularDisk x d n e b L z)).val=
      (1/4:ℝ)•circleRadialCone (capAngularSphereLoop x d b L) z.val :=
  originBallSheet_projection x d n e _

/-- The disk is a literal cut of the original finite body at the SAME
variable-radius parameter, not a replacement representative. -/
theorem capSmallAngularDisk_original (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapSurface x)) (t : I) (c : Circle) :
    capSmallAngularDisk x d n e b L (polarDiskPoint t c)=
      capAngularBodyShrink x d b hb n e (1,(L c,smallBodyTime x d (L c,t))) := by
  change originBallSheet x d n e (smallAngularDisk x d b L (polarDiskPoint t c))=_
  rw [smallAngularDisk_polar]
  exact smallAngularBody_eq_actual x d n e b hb (L c) t

abbrev coneProductPuncturedPair : TopPair.{0} :=
  TopPair.ofSubset (X:=TopCat.of (ℂ × ℂ)) ({0}ᶜ : Set (ℂ × ℂ))

abbrev ambientFourPuncturedPair : TopPair.{0} :=
  TopPair.ofSubset (X:=TopCat.of E4) ({0}ᶜ : Set E4)

def capSmallConeDifference (b c : ℝ) (L K : C(Circle,CapSurface x)) : C(ℂ × ℂ,E4) where
  toFun q:=(1/4:ℝ)•circleConeDifference (capAngularSphereLoop x d b L)
    (capAngularSphereLoop x d c K) q
  continuous_toFun:=(continuous_const : Continuous (fun _ : ℂ × ℂ=>(1/4:ℝ))).smul
    (circleConeDifference (capAngularSphereLoop x d b L)
      (capAngularSphereLoop x d c K)).continuous

theorem capSmallConeDifference_zero_iff (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hbc : b≠c) (L K : C(Circle,CapSurface x)) (q : ℂ × ℂ) :
    capSmallConeDifference x d b c L K q=0 ↔ q=0 := by
  change (1/4:ℝ)•circleConeDifference _ _ q=0 ↔ q=0
  rw [smul_eq_zero]
  simp only [show (1/4:ℝ)≠0 by norm_num,false_or]
  exact circleConeDifference_zero_iff _ _ (capAngularSphereLoops_disjoint x d b c hb hc hbc L K) q

def capSmallConeDifferencePair (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hbc : b≠c) (L K : C(Circle,CapSurface x)) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (capSmallConeDifference x d b c L K)) (by
    intro q hq
    change q≠0 at hq
    change capSmallConeDifference x d b c L K q≠0
    exact fun he=>hq ((capSmallConeDifference_zero_iff x d b c hb hc hbc L K q).mp he))

/-- Exact B-minus-A readback on the actual two disks in ONE original
sheet chart. This is the normal coordinate of the ambient diagonal. -/
theorem capSmallConeDifference_actual (b c : ℝ) (L K : C(Circle,CapSurface x))
    (z w : ComplexUnitDisk) :
    capSmallConeDifference x d b c L K (z.val,w.val)=
      (capBranchedProjection x d n (capSmallAngularDisk x d n e c K w)).val-
      (capBranchedProjection x d n (capSmallAngularDisk x d n e b L z)).val := by
  rw [capSmallAngularDisk_projection,capSmallAngularDisk_projection]
  change (1/4:ℝ)•(circleRadialCone _ w.val-circleRadialCone _ z.val)=_
  exact smul_sub _ _ _

#print axioms capSmallAngularDisk_original
#print axioms capSmallConeDifferencePair
#print axioms capSmallConeDifference_actual
end KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair
