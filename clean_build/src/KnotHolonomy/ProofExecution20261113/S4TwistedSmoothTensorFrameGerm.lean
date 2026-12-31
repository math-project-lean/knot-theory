import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import Mathlib.Geometry.Manifold.BumpFunction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff Bundle TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B190:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8112217028dc_B190_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B190" then
    IO.FS.withFile "B190_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedCovariantDerivative S4StereographicMetric

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "BEGIN"

-- The columns are the original spin and fundamental chart lifts.
private theorem plus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (plusChart a).baseSet := by
  let e := plusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem minus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (minusChart a).baseSet := by
  let e := minusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem fundamental_frame_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
          ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

run_cmd recordBoundary "FRAME_COLUMNS_DONE"

-- Smoothness uses the actual B147 bundle atlas, with the original B160 chart argument.
private theorem plus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ plusBase E a b →
      ∀ (σ : (q : S4) → TwistedPlus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

private theorem minus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ minusBase E a b →
      ∀ (σ : (q : S4) → TwistedMinus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

run_cmd recordBoundary "TENSOR_COORDINATES_DONE"

-- Only the part of the chart coefficient on the support contributes.
private theorem smooth_cutoff_coefficient
    (p : S4) (χ : SmoothBumpFunction (𝓡 4) p)
    (U : Set S4) (hU : IsOpen U) (hχU : tsupport χ ⊆ U)
    (g : S4 → ℂ) (hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ g U) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => χ q • g q) := by
  refine contMDiff_of_tsupport fun q hq => ?_
  have hq' : q ∈ U := hχU (tsupport_smul_subset_left (⇑χ) g hq)
  exact χ.contMDiffAt.smul ((hg q hq').contMDiffAt (hU.mem_nhds hq'))

run_cmd recordBoundary "SCALAR_CUTOFF_DONE"

-- The four coefficients use the original B159 tensor basis.
private def tensorCoordinateBasis : Basis (Fin 2 × Fin 2) ℂ TensorModel :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private theorem tensor_coordinate_basis_sum (z : TensorModel) :
    (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
       (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = z := by
  simpa only [Basis.coord_apply, tensorCoordinateBasis, Basis.tensorProduct_apply', OrthonormalBasis.coe_toBasis] using
    (tensorCoordinateBasis.sum_repr z)

private theorem plus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (z : TwistedPlus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (plusEquiv E a b p hp z)) •
      ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := plusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, plus_equiv_symm_tmul,
        (plusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

private theorem minus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (z : TwistedMinus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (minusEquiv E a b p hp z)) •
      ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := minusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, minus_equiv_symm_tmul,
        (minusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

run_cmd recordBoundary "TENSOR_BASIS_DONE"

run_cmd recordBoundary "PLUS_WHOLE_BEGIN"

theorem twistedPlusSmoothTensorFrameGerm :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p : S4),
let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
∃ (s : Fin 2 → (q : S4) → NativePlus q)
  (t : Fin 2 → (q : S4) → E.Fiber q),
  (∀ i, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q))) ∧
  (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t j q))) ∧
  (∀ (σ : (q : S4) → TwistedPlus E q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
    ∃ (f : (Fin 2 × Fin 2) → S4 → ℂ),
      (∀ ij, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f ij)) ∧
      (∀ᶠ q in 𝓝 p, σ q = ∑ ij : Fin 2 × Fin 2,
        f ij q • ((s ij.1 q) ⊗ₜ[ℂ] (t ij.2 q))) ∧
      (∀ ij, f ij p = b.coord ij (plusEquiv E p p p (plus_base_cover E p) (σ p)))) := by
  classical
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro p
  let U := plusBase E p p
  have hU : IsOpen U := plus_base_open E p p
  have hp : p ∈ U := plus_base_cover E p
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp (hU.mem_nhds hp)
  let s₀ (i : Fin 2) (q : S4) : NativePlus q :=
    (plusChart p).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)
  let t₀ (j : Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E p).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  let s (i : Fin 2) (q : S4) : NativePlus q := χ q • s₀ i q
  let t (j : Fin 2) (q : S4) : E.Fiber q := χ q • t₀ j q
  have hχ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (⇑χ) U := χ.contMDiff.contMDiffOn
  have hs (i : Fin 2) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q)) := by
    have hs₀ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s₀ i q)) U :=
      (plus_frame_column_smooth p i).mono (fun _ h => h.1)
    exact hχ.smul_section_of_tsupport hU hχU hs₀
  have ht (j : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t j q)) := by
    have ht₀ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t₀ j q)) U :=
      (fundamental_frame_column_smooth E p j).mono (fun _ h => h.2)
    exact hχ.smul_section_of_tsupport hU hχU ht₀
  refine ⟨s, t, hs, ht, ?_⟩
  intro σ hσ
  let coord (q : S4) : TensorModel :=
    ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let f (ij : Fin 2 × Fin 2) (q : S4) : ℂ :=
    χ q • tensorCoordinateBasis.coord ij (coord q)
  have hf (ij : Fin 2 × Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f ij) := by
    apply smooth_cutoff_coefficient p χ U hU hχU
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord q :=
      plus_chart_coordinate_smooth_at E p p q hq σ hσ.contMDiffAt
    let L := (tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ
    exact L.contDiff.contMDiff.contMDiffAt.comp q hcoord
  refine ⟨f, hf, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hp, χ.eventuallyEq_one] with q hq hχq
    have hOne : χ q = 1 := hχq
    have hBase : q ∈ plusBase E p p := hq
    simpa only [f, s, t, coord, s₀, t₀, hOne, one_smul, plusPretrivialization,
      Bundle.Pretrivialization.toFun', dif_pos hBase] using
      plus_tensor_frame_expansion E p p q hBase (σ q)
  · intro ij
    simp only [f, χ.eq_one, one_smul, coord, plusPretrivialization,
      Bundle.Pretrivialization.toFun', dif_pos (plus_base_cover E p), tensorCoordinateBasis]

run_cmd recordBoundary "PLUS_WHOLE_DONE"

run_cmd recordBoundary "MINUS_WHOLE_BEGIN"

theorem twistedMinusSmoothTensorFrameGerm :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p : S4),
let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
∃ (s : Fin 2 → (q : S4) → NativeMinus q)
  (t : Fin 2 → (q : S4) → E.Fiber q),
  (∀ i, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q))) ∧
  (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t j q))) ∧
  (∀ (σ : (q : S4) → TwistedMinus E q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
    ∃ (f : (Fin 2 × Fin 2) → S4 → ℂ),
      (∀ ij, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f ij)) ∧
      (∀ᶠ q in 𝓝 p, σ q = ∑ ij : Fin 2 × Fin 2,
        f ij q • ((s ij.1 q) ⊗ₜ[ℂ] (t ij.2 q))) ∧
      (∀ ij, f ij p = b.coord ij (minusEquiv E p p p (minus_base_cover E p) (σ p)))) := by
  classical
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro p
  let U := minusBase E p p
  have hU : IsOpen U := minus_base_open E p p
  have hp : p ∈ U := minus_base_cover E p
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp (hU.mem_nhds hp)
  let s₀ (i : Fin 2) (q : S4) : NativeMinus q :=
    (minusChart p).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)
  let t₀ (j : Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E p).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  let s (i : Fin 2) (q : S4) : NativeMinus q := χ q • s₀ i q
  let t (j : Fin 2) (q : S4) : E.Fiber q := χ q • t₀ j q
  have hχ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (⇑χ) U := χ.contMDiff.contMDiffOn
  have hs (i : Fin 2) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q)) := by
    have hs₀ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s₀ i q)) U :=
      (minus_frame_column_smooth p i).mono (fun _ h => h.1)
    exact hχ.smul_section_of_tsupport hU hχU hs₀
  have ht (j : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t j q)) := by
    have ht₀ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t₀ j q)) U :=
      (fundamental_frame_column_smooth E p j).mono (fun _ h => h.2)
    exact hχ.smul_section_of_tsupport hU hχU ht₀
  refine ⟨s, t, hs, ht, ?_⟩
  intro σ hσ
  let coord (q : S4) : TensorModel :=
    ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let f (ij : Fin 2 × Fin 2) (q : S4) : ℂ :=
    χ q • tensorCoordinateBasis.coord ij (coord q)
  have hf (ij : Fin 2 × Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f ij) := by
    apply smooth_cutoff_coefficient p χ U hU hχU
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord q :=
      minus_chart_coordinate_smooth_at E p p q hq σ hσ.contMDiffAt
    let L := (tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ
    exact L.contDiff.contMDiff.contMDiffAt.comp q hcoord
  refine ⟨f, hf, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hp, χ.eventuallyEq_one] with q hq hχq
    have hOne : χ q = 1 := hχq
    have hBase : q ∈ minusBase E p p := hq
    simpa only [f, s, t, coord, s₀, t₀, hOne, one_smul, minusPretrivialization,
      Bundle.Pretrivialization.toFun', dif_pos hBase] using
      minus_tensor_frame_expansion E p p q hBase (σ q)
  · intro ij
    simp only [f, χ.eq_one, one_smul, coord, minusPretrivialization,
      Bundle.Pretrivialization.toFun', dif_pos (minus_base_cover E p), tensorCoordinateBasis]

run_cmd recordBoundary "MINUS_WHOLE_DONE"

end KnotHolonomy.ProofExecution20261113.S4TwistedSmoothTensorFrameGerm

-- Keep the exact B159 dictionaries for the generated whole-type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "EXPECTED_DICTIONARIES_READY"

run_cmd recordBoundary "SOURCE_EOF"
