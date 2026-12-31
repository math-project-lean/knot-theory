import KnotHolonomy.FullContracts20261013.BoundaryModelRetained
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open MeasureTheory
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 14000000
set_option maxRecDepth 10800
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Topology.CircleFundamentalGroup
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalFormHasTheExactFullPullbackToEachSmallTorus

theorem the_native_normal_form_pulls_back_on_every_tangent_to_the_meridian_rate_and_the_actual_longitude_covector :
  ∀ (K : Representative) (A : FlatConnection K) (freq : ℝ)
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ), NativeCollarNormalForm K A.val.val freq β R →
    ∀ (r : ℝ) (hr : 0 < r) (ht : r < tubeRadius K), r < R →
    ∀ (q : TorusSource) (u : TangentSpace torusModel q),
      A.val.val (radialTubePoint K r hr ht q)
        (mfderiv torusModel (𝓡 3) (radialTubePoint K r hr ht) q u) =
          (-freq * (torusAngularForm q u).1 + β q.1 u.1) •
            KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro K A freq β R hcollar r hr ht hrR q u
  have hrad (x : TorusSource) : ‖(radialSource r x).2‖ = r :=
    (radialSource_norm r x).trans (abs_of_pos hr)
  let γ (x : TorusSource) : nativeTubeSourceOpen K := ⟨radialSource r x, by
    constructor
    · change ‖(radialSource r x).2‖ < tubeRadius K
      rwa [hrad]
    · change (radialSource r x).2 ≠ 0
      intro hn
      exact hr.ne' (by rw [← hrad x, hn, norm_zero])⟩
  have hγ : ContMDiff torusModel sourceModel ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) γ).mp (radialSource_contMDiff r)
  let v := mfderiv torusModel sourceModel γ q u
  let inc : nativeTubeSourceOpen K → Source := fun z => (z : Source)
  have hinc : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  have hdγ := (hγ q).mdifferentiableAt (by simp)
  have hincγ := mfderiv_comp q ((hinc (γ q)).mdifferentiableAt (by simp)) hdγ
  have hv : nativeTubeSourceDerivativeEquiv K (γ q) v =
      mfderiv torusModel sourceModel (radialSource r) q u := by
    change (mfderiv sourceModel sourceModel inc (γ q))
      (mfderiv torusModel sourceModel γ q u) = _
    exact congrArg (fun L => L u) hincγ.symm
  have hlong : (nativeTubeSourceDerivativeEquiv K (γ q) v).1 = u.1 := by
    rw [hv]
    have hfst : MDifferentiableAt sourceModel (𝓡 1) (Prod.fst : Source → Circle)
        (radialSource r q) := mdifferentiableAt_fst
    have hd := mfderiv_comp q hfst ((radialSource_contMDiff r q).mdifferentiableAt (by simp))
    have hcomp : (Prod.fst : Source → Circle) ∘ radialSource r =
        (Prod.fst : TorusSource → Circle) := rfl
    rw [hcomp, mfderiv_fst, mfderiv_fst] at hd
    exact congrArg (fun L : TangentSpace torusModel q →L[ℝ] TangentSpace (𝓡 1) q.1 =>
      L u) hd.symm
  have hang : sourceAngularForm (γ q : Source) (nativeTubeSourceDerivativeEquiv K (γ q) v) =
      (torusAngularForm q u).1 := by
    rw [hv]
    exact sourceAngularForm_radialSource r hr.ne' q u
  have hnorm : ‖(γ q).1.2‖ < R := (hrad q).trans_lt hrR
  have hread := hcollar (γ q) hnorm v
  rw [hang, hlong, ← add_smul] at hread
  have heq : radialTubePoint K r hr ht = nativeTubeParam K ∘ γ := by
    funext x
    apply Subtype.ext
    rfl
  rw [heq, mfderiv_comp q (((nativeTubeParam_contMDiff K) (γ q)).mdifferentiableAt (by simp)) hdγ]
  exact hread

end KnotHolonomy.ProofExecution20261113.OriginalNormalFormHasTheExactFullPullbackToEachSmallTorus
