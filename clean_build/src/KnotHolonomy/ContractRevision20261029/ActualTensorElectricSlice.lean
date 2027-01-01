import KnotHolonomy.ContractRevision20261029.ActualEndTensorTemporalJet

/-! The literal electric one-form of an arbitrary original rank-two
tensor. Every genuine smooth curvature core gives a native smooth
boundary one-form; its values are exactly T(outward time, spatial lift).
No smoothness is required of a later weak curvature limit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTensorElectricSlice
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeProductEndElectricForm NativeProductEndAdjointFrame
open NativeEndHilbertAlongMap NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndTensorReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualTensorElectricSlice (T : CovariantTensor S.bundle 2) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    TangentSpace (𝓡 3) x →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint S.completion side t x
  (nativeProductEndHilbertFrame S.bundle side (x.val,t) hp).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((T q).toContinuousLinearMap
      (fun _ => ASDGeometry.endVector S.completion side (x.val,t) hp (0,1)) 1).comp
      (nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp))

theorem actualTensorElectricSlice_apply (T : CovariantTensor S.bundle 2) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
    actualTensorElectricSlice S T side t x X =
      nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
        (T (nativeProductEndSlicePoint S.completion side t x)
          ![ASDGeometry.endVector S.completion side (x.val,t) hp (0,1),
            nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp X]) := by
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint S.completion side t x
  let e0 := ASDGeometry.endVector S.completion side (x.val,t) hp (0,1)
  let eX := nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp X
  change nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
      (T q (Function.update (fun _ : Fin 2 => e0) 1 eX)) =
    nativeProductEndHilbertFrame S.bundle side (x.val,t) hp (T q ![e0,eX])
  have he : Function.update (fun _ : Fin 2 => e0) 1 eX = ![e0,eX] := by
    funext j
    fin_cases j <;> simp
  rw [he]

theorem actualTensorElectricSlice_same_field (F : ASDClosedGraph.TwoForm S.bundle)
    (side : Bool) (t : Completion.PositiveTime) :
    actualTensorElectricSlice S (fun q => (F q).toContinuousMultilinearMap) side t =
      nativeProductEndElectricField S.bundle F side t := rfl

theorem actualTensorElectricSlice_frame (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (i : Fin 3) :
    actualTensorElectricSlice S T side t x
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x i) =
      actualEndTensorComponent S T z0 side ![0,i.succ] (x,t) := by
  rw [actualTensorElectricSlice_apply]
  unfold actualEndTensorComponent
  dsimp only
  congr 2
  funext j
  fin_cases j <;> rfl

theorem actualTensorElectricSlice_evaluation_contMDiff
    (T : CovariantTensor S.bundle 2)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (side : Bool) (t : Completion.PositiveTime) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3)
          (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) =>
        actualTensorElectricSlice S T side t z.proj z.2) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z
  let f := nativeProductEndSlicePoint S.completion side t
  let anchor : physicalEndOpen S.completion side := ⟨f z.proj,⟨(z.proj.val,t),rfl⟩⟩
  let time := actualOutwardTimeField S.completion side anchor
  have hf := nativeProductEndSlicePoint_contMDiff S.completion side t
  have hbase : ContMDiff (𝓡 3).tangent (𝓡 4) ∞
      (fun y : TangentBundle (𝓡 3)
          (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) =>
        f y.proj) := hf.comp (Bundle.contMDiff_proj _)
  have hvec := hf.contMDiff_tangentMap (m := ∞) (by simp)
  have htime := (actualOutwardTimeField_contMDiffAt S.completion side anchor
    (f z.proj) ⟨(z.proj.val,t),rfl⟩).comp z (hbase z)
  have hs := nativeEndTensorCoefficient_along_contMDiffAt S.bundle S.adjoint side T
    (fun y : TangentBundle (𝓡 3)
      (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) => f y.proj)
    (fun j y => Fin.cases (time (f y.proj))
      (fun _ => mfderiv (𝓡 3) (𝓡 4) f y.proj y.2) j)
    z ⟨(z.proj.val,t),rfl⟩ hT (hbase z)
    (fun j => Fin.cases htime (fun _ => hvec z) j)
  apply hs.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (y.proj.val,t)).mpr y.proj.property
  change actualTensorElectricSlice S T side t y.proj y.2 =
    nativeEndHilbertCoefficient S.bundle side (f y.proj)
      (T (f y.proj) (fun j => Fin.cases (time (f y.proj))
        (fun _ => mfderiv (𝓡 3) (𝓡 4) f y.proj y.2) j))
  rw [actualTensorElectricSlice_apply]
  have ht0 := actualOutwardTimeField_atPoint S.completion side anchor (y.proj,t)
  have hsp := nativeProductEndSlicePoint_mfderiv S.completion side t y.proj y.2
  have hv : (fun j : Fin 2 => Fin.cases (time (f y.proj))
      (fun _ => mfderiv (𝓡 3) (𝓡 4) f y.proj y.2) j) =
      ![ASDGeometry.endVector S.completion side (y.proj.val,t) hp (0,1),
        nativeProductEndSpatialLift (G := S.completion) side (y.proj.val,t) hp y.2] := by
    funext j
    fin_cases j
    · exact ht0
    · exact hsp
  rw [hv]
  exact (nativeEndHilbertCoefficient_product S.bundle side (y.proj.val,t) hp _).symm

def actualTensorElectricSmoothSlice (T : CovariantTensor S.bundle 2)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (side : Bool) (t : Completion.PositiveTime) :
    ConeSmoothOneForm (ASDGeometry.endKnot (K := K) side) SU2HilbertTrace.HilbertSU2 :=
  ⟨actualTensorElectricSlice S T side t,
    tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
      (actualTensorElectricSlice_evaluation_contMDiff S T hT side t)⟩

#print axioms actualTensorElectricSlice_evaluation_contMDiff
#print axioms actualTensorElectricSlice_same_field
end KnotHolonomy.ContractRevision20261029.ActualTensorElectricSlice
end
