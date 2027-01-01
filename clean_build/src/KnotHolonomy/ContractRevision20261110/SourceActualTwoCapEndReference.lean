import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame
import KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertSpatial

/-!
The unchanged original EndReferenceCondition, read in the actual end
Hilbert frame, and its exact connection to the original full-cover
referenceCoverCoefficients. Both derivatives act on the same physical
section, point and tangent. No independent reference, connection law,
flatness witness or frame transition equation is supplied as an input.

The final theorem is the actual connection readback needed to identify
cap parallel-gauge columns with the original regular coefficient PDE.
It does not assert that those columns have already been extended to the
axis, nor that the global closed-cap bundle/operator is assembled.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndReference
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndAdjointConnection NativeEndHilbertAlongMap NativeEndParameterGeometry
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open NativeCoverCoefficientCurvature
open SourceActualTwoCapEndFrame

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def actualEndHilbertSection (side : Bool) (T : Section E) :
    ASDGeometry.Complement G → SU2HilbertTrace.HilbertSU2 :=
  fun q => nativeEndHilbertCoefficient E side q (T q)

theorem actualEndHilbertSection_contMDiffAt (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (actualEndHilbertSection E side T) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeEndHilbertCoefficient_along_contMDiffAt E J side id T q hq (hT q)

theorem actualEndHilbertSection_mvfderiv (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mvfderiv (𝓡 4) (actualEndHilbertSection E side T) q X =
      nativeEndHilbertReadout
        (mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T
          (EuclideanSpace.basisFun (Fin 2) ℂ 0)) q X,
         mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T
          (EuclideanSpace.basisFun (Fin 2) ℂ 1)) q X) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := fun r =>
    (nativeEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0) r,
     nativeEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1) r)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,SU2Model × SU2Model) f q :=
    ((nativeEndAdjointColumn_contMDiffAt E J side T hT _ q hq).prodMk_space
      (nativeEndAdjointColumn_contMDiffAt E J side T hT _ q hq)).mdifferentiableAt (by simp)
  have hr := congrArg (fun L => L X)
    (clm_mvfderiv_comp (𝓡 4) nativeEndHilbertReadout hf)
  have h0 := congrArg (fun L => L X)
    (clm_mvfderiv_comp (𝓡 4) (ContinuousLinearMap.fst ℝ SU2Model SU2Model) hf)
  have h1 := congrArg (fun L => L X)
    (clm_mvfderiv_comp (𝓡 4) (ContinuousLinearMap.snd ℝ SU2Model SU2Model) hf)
  change mvfderiv (𝓡 4) (actualEndHilbertSection E side T) q X =
    nativeEndHilbertReadout (mvfderiv (𝓡 4) f q X) at hr
  change mvfderiv (𝓡 4)
    (nativeEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 0)) q X =
      (mvfderiv (𝓡 4) f q X).1 at h0
  change mvfderiv (𝓡 4)
    (nativeEndAdjointColumn E side T (EuclideanSpace.basisFun (Fin 2) ℂ 1)) q X =
      (mvfderiv (𝓡 4) f q X).2 at h1
  rw [hr,h0,h1]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The original reference derivative in the SAME end Hilbert frame,
for every actual physical tangent direction. -/
theorem actualEndHilbertReference_physical (side : Bool) (anchor : physicalEndOpen G side)
    (T : Section E) (hT : SmoothSection E J T)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeEndHilbertCoefficient E side q (Dref.val T q X) =
      mvfderiv (𝓡 4) (actualEndHilbertSection E side T) q X +
        SU2HilbertTrace.adjoint
          ⟨(B side).val (endBoundary G side anchor q)
            (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X),
            (B side).property.1 _ _⟩
          (nativeEndHilbertCoefficient E side q (T q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let v0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let v1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let Bx : su2 := ⟨(B side).val (endBoundary G side anchor q)
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X),(B side).property.1 _ _⟩
  let c := fun v => AdjointFiber.toEnd SU2Model (actualEndAdjointFrame E side q hq (T q)) v
  let d0 := mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T v0) q X
  let d1 := mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T v1) q X
  let k := fun v : SU2Model =>
    WithLp.toLp 2 (fun i => ∑ j : Fin 2, (Bx : Matrix2) i j * c v j) -
      c (WithLp.toLp 2 (fun i => ∑ j : Fin 2, (Bx : Matrix2) i j * v j))
  have h0 := nativeEndAdjointConnection_column E J Aref Dref B hA side anchor T hT q hq ht X v0
  have h1 := nativeEndAdjointConnection_column E J Aref Dref B hA side anchor T hT q hq ht X v1
  dsimp only at h0 h1
  simp only [nativeEndAdjointValue_eq_actualFrame E side q hq] at h0 h1
  have hpairs :
      (nativeEndAdjointValue E side q (Dref.val T q X) v0,
       nativeEndAdjointValue E side q (Dref.val T q X) v1) = (d0,d1) + (k v0,k v1) := by
    apply Prod.ext
    · change nativeEndAdjointValue E side q (Dref.val T q X) v0 = d0 + k v0
      rw [nativeEndAdjointValue_eq_actualFrame E side q hq]
      change AdjointFiber.toEnd SU2Model
        (actualEndAdjointFrame E side q hq (Dref.val T q X)) v0 = d0 + k v0
      rw [h0]
      dsimp only [d0,k,c,Bx]
      abel
    · change nativeEndAdjointValue E side q (Dref.val T q X) v1 = d1 + k v1
      rw [nativeEndAdjointValue_eq_actualFrame E side q hq]
      change AdjointFiber.toEnd SU2Model
        (actualEndAdjointFrame E side q hq (Dref.val T q X)) v1 = d1 + k v1
      rw [h1]
      dsimp only [d1,k,c,Bx]
      abel
  have hk : nativeEndHilbertReadout (k v0,k v1) =
      SU2HilbertTrace.adjoint Bx (nativeEndHilbertCoefficient E side q (T q)) := by
    rw [actualEndHilbertFrame_readout E side q hq]
    exact nativeEndHilbertReadout_matrix_commutator Bx (actualEndAdjointFrame E side q hq (T q))
  have h := congrArg nativeEndHilbertReadout hpairs
  rw [map_add,hk] at h
  rw [actualEndHilbertSection_mvfderiv E J side T hT q hq]
  exact h

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions) (s : Completion.Surface d)

include hS in
/-- Exact physical-to-regular reference connection readback. The actual
regular coefficient is the original `referenceCoverCoefficients S hS s`;
the original hS.ends and hS.coverConnection discharge the two sides. -/
theorem originalReference_endFrame_readback
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let q := coverPoint nu (S.atlas.charts s).chart z
    let X := coverTangent nu (S.atlas.charts s).chart z v
    actualEndToOriginalFrame S.bundle (S.atlas.charts s) side z hz
      (mvfderiv (𝓡 4) (actualEndHilbertSection S.bundle side T) q X +
        SU2HilbertTrace.adjoint
          ⟨(S.boundary side).val (endBoundary S.completion side anchor q)
            (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X),
            (S.boundary side).property.1 _ _⟩
          (nativeEndHilbertCoefficient S.bundle side q (T q))) =
      fderiv ℝ (localLift S.bundle (S.atlas.charts s) T) z.val v +
        referenceCoverCoefficients S hS s z.val v
          (localLift S.bundle (S.atlas.charts s) T z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let X := coverTangent nu C.chart z v
  dsimp only
  have he := actualEndHilbertReference_physical S.bundle S.adjoint S.reference S.nativeAdjoint
    S.boundary hS.ends side anchor T hT q hz ht X
  have hc := (referenceCoverCoefficients_condition S hS s).2.2 T hT z v
  rw [fderivWithin_of_isOpen C.offAxis_open z.property] at hc
  calc
    _ = actualEndToOriginalFrame S.bundle C side z hz
        (nativeEndHilbertCoefficient S.bundle side q (S.nativeAdjoint.val T q X)) :=
      congrArg (actualEndToOriginalFrame S.bundle C side z hz) he.symm
    _ = C.fiberIsometry z (S.nativeAdjoint.val T q X) :=
      actualEndToOriginalFrame_physical S.bundle C side z hz _
    _ = _ := hc.symm

#print axioms actualEndHilbertReference_physical
#print axioms originalReference_endFrame_readback
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndReference
