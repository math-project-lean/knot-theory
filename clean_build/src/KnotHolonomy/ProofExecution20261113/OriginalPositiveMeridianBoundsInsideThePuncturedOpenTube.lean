import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
import KnotHolonomy.Family.KnotTubularNeighborhood
import KnotHolonomy.Family.KnotBoundaryTorus
import KnotHolonomy.Family.KnotComplement
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Topology.CircleFundamentalGroup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Topology.CircleFundamentalGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianBoundsInsideThePuncturedOpenTube

theorem the_native_positive_meridian_lifts_to_the_actual_overlap_and_bounds_in_the_opposite_punctured_tube :
  ∀ (K : Representative) (s : Circle), s ≠ 1 →
    let X := ↥({K s}ᶜ : Set S3)
    let U : Set X := {x | x.val ∈ (tubeImageOpen K : Set S3)}
    let A : Set X := {x | x.val ∈ (complementOpen K : Set S3)}
    ∃ (x : ↥(actualIntersectionInU X U A)) (γ : Path x x) (r : ℝ),
      0 < r ∧ r < tubeRadius K ∧
      (∀ t, (γ t).val.val.val = (collarPositiveMeridian K t).val) ∧
      (∀ t, (γ t).val.val.val = tubeMap K (1, r • circleCoordinates (positiveLoop t))) ∧
      (γ.map (continuous_subtype_val : Continuous (fun p : ↥(actualIntersectionInU X U A) => p.val))).Homotopic
        (Path.refl x.val) := by
  intro K s hs X U A
  let E := EuclideanSpace ℝ (Fin 2)
  let D := Metric.ball (0 : E) (tubeRadius K)
  have h0 : (0 : E) ∈ D := by
    simpa only [D,Metric.mem_ball,dist_self] using tubeRadius_pos K
  let _ : ContractibleSpace ↥D :=
    (convex_ball (0 : E) (tubeRadius K)).contractibleSpace ⟨0,h0⟩
  have hmem (v : ↥D) : ((1 : Circle),v.val) ∈ (tubeDomainOpen K : Set Source) := by
    change ‖v.val‖ < tubeRadius K
    simpa only [D,Metric.mem_ball,dist_zero_right] using v.property
  have havoid (v : ↥D) : tubeMap K (1,v.val) ∈ ({K s}ᶜ : Set S3) := by
    have hz : (s,(0 : E)) ∈ (tubeDomainOpen K : Set Source) := by
      change ‖(0 : E)‖ < tubeRadius K
      rw [norm_zero]
      exact tubeRadius_pos K
    change tubeMap K (1,v.val) ≠ K s
    intro he
    have hpair := tubeMap_injOn K (hmem v) hz (he.trans (tubeMap_zero K s).symm)
    exact hs (congrArg Prod.fst hpair.symm)
  let F : ↥D → ↥U := fun v =>
    ⟨⟨tubeMap K (1,v.val),havoid v⟩,⟨(1,v.val),hmem v,rfl⟩⟩
  have hF : Continuous F := by
    have h : Continuous (fun v : ↥D => tubeMap K (1,v.val)) :=
      (tubeMap_contMDiff K).continuous.comp (continuous_const.prodMk continuous_subtype_val)
    exact (h.subtype_mk havoid).subtype_mk (fun v => ⟨(1,v.val),hmem v,rfl⟩)
  let r := collarBaseRadius K
  have hr : 0 < r := collarBaseRadius_pos K
  have hrt : r < tubeRadius K := collarBaseRadius_lt_tube K
  have hin (z : Circle) : r • circleCoordinates z ∈ D := by
    change dist (r • circleCoordinates z) 0 < tubeRadius K
    rw [dist_zero_right,norm_smul,circleCoordinates_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    exact hrt
  let w : Circle → ↥D := fun z => ⟨r • circleCoordinates z,hin z⟩
  have hw : Continuous w := by
    have hrconst : Continuous (fun _ : Circle => r) := continuous_const
    have hraw : Continuous (fun z : Circle => r • circleCoordinates z) :=
      hrconst.smul circleCoordinates_contMDiff.continuous
    unfold w
    exact hraw.subtype_mk hin
  have hA (z : Circle) : F (w z) ∈ actualIntersectionInU X U A :=
    (radialMeridianCircleMap K r hr hrt 1 z).property
  let G : Circle → ↥(actualIntersectionInU X U A) := fun z => ⟨F (w z),hA z⟩
  have hG : Continuous G := (hF.comp hw).subtype_mk hA
  refine ⟨G 1,positiveLoop.map hG,r,hr,hrt,?_,?_,?_⟩
  · intro t
    exact (collarPositiveMeridian_actual K t).symm
  · intro t
    rfl
  · have hnull := SimplyConnectedSpace.paths_homotopic (positiveLoop.map hw) (Path.refl (w 1))
    exact hnull.map (⟨F,hF⟩ : ContinuousMap ↥D ↥U)

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianBoundsInsideThePuncturedOpenTube
