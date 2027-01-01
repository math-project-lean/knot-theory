import KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The genuine metric Gram matrix in the actual global product-end
chart is the original three-dimensional coordinate Gram matrix with
one unchanged time direction.  Its determinant is therefore exactly the
original patched-cone coordinate determinant, rather than a new density. -/
/-! E21 SOURCE ONLY. Port of an unadopted CP028 source candidate.
The original source and its failed/unexecuted status remain preserved.
No theorem in this new module is qualified until exact source and fresh
all-owned native audits pass. Actual metric, charts, measures, time and
physical end map remain the original objects. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateGram
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeProductEndCoordinateSplit ActualProductEndCoordinateChart
open NativeProductEndSmoothOneForm NativeRiemannianParameterGram

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The differential is obtained by differentiating the actual chart
identity on the original product, using the proved inverse of the actual
boundary coordinate differential. -/
theorem nativeProductEndPhysicalChart_mfderiv
    (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) (u : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (nativeProductEndPhysicalChart G z₀ side)
        (nativeProductEndCoordinates K z₀ side p) u =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p
        (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z₀ p.1
          (nativeEndCoordinateSplit u).1,(nativeEndCoordinateSplit u).2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let v : TangentSpace Completion.ambientEndModel p :=
    (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z₀ p.1
      (nativeEndCoordinateSplit u).1,(nativeEndCoordinateSplit u).2)
  have hv : mfderiv Completion.ambientEndModel 𝓘(ℝ,Model 4)
      (nativeProductEndCoordinates K z₀ side) p v = u := by
    rw [nativeProductEndCoordinates_mfderiv]
    change nativeEndCoordinateSplit.symm
      (mvfderiv (𝓡 3) (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀) p.1
        (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z₀ p.1
          (nativeEndCoordinateSplit u).1),(nativeEndCoordinateSplit u).2) = u
    rw [complementCoordinateFrame_velocity]
    exact nativeEndCoordinateSplit.symm_apply_apply u
  have hs : nativeProductEndCoordinates K z₀ side p ∈
      (nativeProductEndPhysicalChart G z₀ side).source := by
    rw [nativeProductEndPhysicalChart_source]
    exact ⟨p,rfl⟩
  have hf := ((nativeProductEndPhysicalChart_contMDiffOn G z₀ side _ hs).contMDiffAt
    ((nativeProductEndPhysicalChart G z₀ side).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hc := (nativeProductEndCoordinates_contMDiff K z₀ side p).mdifferentiableAt (by simp)
  have he : nativeProductEndPhysicalChart G z₀ side ∘ nativeProductEndCoordinates K z₀ side
      =ᶠ[𝓝 p] nativeProductEndPoint G side :=
    Filter.Eventually.of_forall (nativeProductEndPhysicalChart_coordinates G z₀ side)
  have hd := he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  rw [mfderiv_comp p hf hc] at hd
  have h := congrArg (fun L => L v) hd
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndCoordinates K z₀ side p)
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,Model 4)
        (nativeProductEndCoordinates K z₀ side) p v) =
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v at h
  rwa [hv] at h

/-- The Gram pairing is computed in the original coordinate frame and
the same real time.  In particular every cross term is genuinely zero. -/
theorem nativeProductEndPhysicalChart_metric
    (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D)
    (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (u v : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPhysicalChart G z₀ side
        (nativeProductEndCoordinates K z₀ side p))
      (actualParameterTangent G (nativeProductEndPhysicalChart G z₀ side)
        (nativeProductEndCoordinates K z₀ side p) u)
      (actualParameterTangent G (nativeProductEndPhysicalChart G z₀ side)
        (nativeProductEndCoordinates K z₀ side p) v) =
      (nativeEndCoordinateSplit u).2 * (nativeEndCoordinateSplit v).2 +
        patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1
          (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z₀ p.1
            (nativeEndCoordinateSplit u).1)
          (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z₀ p.1
            (nativeEndCoordinateSplit v).1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change D.metric.tensor _
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndCoordinates K z₀ side p) u)
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndCoordinates K z₀ side p) v) = _
  rw [nativeProductEndPhysicalChart_mfderiv,nativeProductEndPhysicalChart_mfderiv,
    nativeProductEndPhysicalChart_coordinates]
  exact nativeProductEndPoint_metric G nu D hD side p ht _ _

def nativeEndProductGram (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i => Fin.lastCases 0 (fun j => H i j) j) i

theorem nativeEndProductGram_det (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (nativeEndProductGram H).det = H.det := by
  have he : nativeEndProductGram H = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks H 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

private theorem nativePatchedConeInner_zero_left (L : Representative) (r : ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) (v : TangentSpace (𝓡 3) x) :
    patchedConeInner L r x 0 v = 0 := by
  simpa only [zero_smul,zero_mul] using patchedConeInner_smul_left L r 0 x v v

private theorem nativePatchedConeInner_zero_right (L : Representative) (r : ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) (v : TangentSpace (𝓡 3) x) :
    patchedConeInner L r x v 0 = 0 := by
  rw [patchedConeInner_symmetric]
  exact nativePatchedConeInner_zero_left L r x v

theorem nativeProductEndPhysicalChart_gram
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualParameterGram G D.metric (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndCoordinates K z₀ side p) =
      nativeEndProductGram (patchedConeCoordinateGram (ASDGeometry.endKnot (K := K) side)
        (nu : ℝ) z₀ p.1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have htime : nativeEndCoordinateSplit
      (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.last 3)) = (0,1) :=
    nativeEndCoordinateSplit_basis_time
  ext i j
  change D.metric.tensor _ _ _ = _
  rw [nativeProductEndPhysicalChart_metric G nu D hD z₀ side p ht]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [htime,one_mul,map_zero,
        nativePatchedConeInner_zero_left,add_zero,nativeEndProductGram,
        Fin.lastCases_last]
    · simp only [htime,nativeEndCoordinateSplit_basis_spatial,
        mul_zero,map_zero,nativePatchedConeInner_zero_left,add_zero,
        nativeEndProductGram,Fin.lastCases_last,Fin.lastCases_castSucc]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [htime,nativeEndCoordinateSplit_basis_spatial,
        zero_mul,map_zero,nativePatchedConeInner_zero_right,add_zero,
        nativeEndProductGram,Fin.lastCases_last,Fin.lastCases_castSucc]
    · simp only [nativeEndCoordinateSplit_basis_spatial,zero_mul,zero_add,
        nativeEndProductGram,Fin.lastCases_castSucc,patchedConeCoordinateGram]

theorem nativeProductEndPhysicalChart_gram_det
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (actualParameterGram G D.metric (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndCoordinates K z₀ side p)).det =
      (patchedConeCoordinateGram (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ p.1).det := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndPhysicalChart_gram G nu D hD z₀ side p ht,nativeEndProductGram_det]

#print axioms nativeProductEndPhysicalChart_mfderiv
#print axioms nativeProductEndPhysicalChart_gram_det

end KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateGram
