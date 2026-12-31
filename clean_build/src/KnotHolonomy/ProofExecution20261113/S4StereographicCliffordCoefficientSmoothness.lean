import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

open Set Bundle Manifold Module ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace Topology

namespace KnotHolonomy.ProofExecution20261113.S4StereographicCliffordCoefficientSmoothness

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B296:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_20a400c59df5_B296_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B296" then
    IO.FS.withFile "B296_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private theorem affine_real_smul {T F : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup F] [Module ℝ F] (f : T → F)
    (hLine : ∀ (v w : T) (r : ℝ), f (v + r • w) = f v + r • f w)
    (r : ℝ) (v : T) : f (r • v) = r • f v := by
  have hZero : f 0 = 0 := by
    have h : f 0 + 0 = f 0 + f 0 := by
      simpa only [one_smul, add_zero] using hLine 0 0 1
    exact (add_left_cancel h).symm
  simpa only [zero_add, hZero] using hLine 0 v r

private theorem unitary_coordinates_real_smul {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (col : Column → F) (r : ℝ) (z : F) :
    (WithLp.toLp 2 (fun k : Column => inner ℂ (col k) (r • z)) : Coordinates) =
      r • (WithLp.toLp 2 (fun k : Column => inner ℂ (col k) z) : Coordinates) := by
  have hScalar : (r : ℂ) • z = r • z := algebraMap_smul ℂ r z
  apply PiLp.ext
  intro k
  change inner ℂ (col k) (r • z) = r • inner ℂ (col k) z
  rw [← hScalar]
  exact inner_smul_real_right (𝕜 := ℂ) (col k) z r

private theorem dual_scale_smooth :
    ContDiff ℝ ∞ (fun x : E4 => (conformalFactor x ^ 2)⁻¹) := by
  have hDen : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hFactor : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDen (fun x => (denominator_positive x).ne')
  exact (hFactor.pow 2).inv (fun x => pow_ne_zero 2 (conformalFactor_positive x).ne')

private theorem local_stereographic_direction_smooth (c : Bool) (O : Set E4)
    (hO : IsOpen O) (i : Fin 4)
    (F : (p : S4) → TangentSpace (𝓡 4) p → Coordinates)
    (hScale : ∀ (p : S4) (z : TangentSpace (𝓡 4) p) (r : ℝ), F p (r • z) = r • F p z)
    (hApply : ∀ V : (p : S4) → TangentSpace (𝓡 4) p,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) →
      ContDiffOn ℝ ∞ (fun x : E4 => F (sphereMap c x) (V (sphereMap c x))) O) :
    ContDiffOn ℝ ∞ (fun x : E4 => F (sphereMap c x)
      ((conformalFactor x ^ 2)⁻¹ • nativeTangent c x (basis i))) O := by
  intro x hx
  have hSingleton : ({x} : Set E4) ⊆ O := Set.singleton_subset_iff.mpr hx
  obtain ⟨V, W, hV, hW, hIn, hSub, _, hValue⟩ :=
    S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact c {x} O
      isCompact_singleton hO hSingleton i
  have hxW : x ∈ W := hIn (Set.mem_singleton x)
  have hSmooth : ContDiffOn ℝ ∞ (fun y : E4 =>
      (conformalFactor y ^ 2)⁻¹ • F (sphereMap c y) (V (sphereMap c y))) W :=
    dual_scale_smooth.contDiffOn.smul ((hApply V hV).mono hSub)
  have hReadout : ContDiffOn ℝ ∞ (fun y : E4 => F (sphereMap c y)
      ((conformalFactor y ^ 2)⁻¹ • nativeTangent c y (basis i))) W := by
    apply hSmooth.congr
    intro y hy
    rw [hScale, (hValue y hy).1]
  exact (hReadout.contDiffAt (hW.mem_nhds hxW)).contDiffWithinAt

run_cmd recordBoundary "NATIVE_TANGENT_LOCALIZATION_AND_REAL_SCALING_END"


private abbrev plusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (j : Column) (p : S4) : TwistedPlus E p :=
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)

private abbrev minusColumn (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4)
    (j : Column) (p : S4) : TwistedMinus E p :=
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)

private abbrev plusReadout (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4)
    (z : TwistedPlus E p) : Coordinates :=
  WithLp.toLp 2 (fun k : Column => inner ℂ (plusColumn E a b k p) z)

private abbrev minusReadout (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4)
    (z : TwistedMinus E p) : Coordinates :=
  WithLp.toLp 2 (fun k : Column => inner ℂ (minusColumn E a b k p) z)

private theorem plus_smoothed_axis_readout :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4) (V : (p : S4) → TangentSpace (𝓡 4) p) (j : Column),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => minusReadout E a b p
          (S4TwistedClifford.twistedCliffordPlus E p (V p) (plusColumn E a b j p)))
        (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro a b V j hV
  let U := S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b
  have hColumn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p
        (plusColumn E a b j p)) U :=
    ((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).1 j).mono Set.inter_subset_left
  have hHom : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
        (E := fun q : S4 => TwistedPlus E q →L[ℝ] TwistedMinus E q) p
        ((S4TwistedClifford.twistedCliffordPlus E p (V p)).restrictScalars ℝ)) U :=
    ((S4TwistedCliffordSmooth.twisted_clifford_hom_smooth.1 E).comp hV).contMDiffOn
  let intoTarget (p : S4) : Bundle.TotalSpace TensorModel (TwistedMinus E) :=
    Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p
      (S4TwistedClifford.twistedCliffordPlus E p (V p) (plusColumn E a b j p))
  have hApplied : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ intoTarget U := by
    simpa only [intoTarget, ContinuousLinearMap.coe_restrictScalars'] using hHom.clm_bundle_apply hColumn
  let readout (q : Bundle.TotalSpace TensorModel (TwistedMinus E)) : Coordinates :=
    minusReadout E a b q.proj q.snd
  have hCoordinate : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      readout (Bundle.TotalSpace.proj ⁻¹' S4LocalTwistedCharts.minusBase E a b) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).1
  have hMaps : MapsTo intoTarget U (Bundle.TotalSpace.proj ⁻¹' S4LocalTwistedCharts.minusBase E a b) :=
    fun _ hp => hp.2
  change ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞ (readout ∘ intoTarget) U
  exact hCoordinate.comp hApplied hMaps

run_cmd recordBoundary "PLUS_ACTUAL_UNSCALED_AXIS_SMOOTH_END"

private theorem minus_smoothed_axis_readout :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4) (V : (p : S4) → TangentSpace (𝓡 4) p) (j : Column),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => plusReadout E a b p
          (S4TwistedClifford.twistedCliffordMinus E p (V p) (minusColumn E a b j p)))
        (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro a b V j hV
  let U := S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b
  have hColumn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p
        (minusColumn E a b j p)) U :=
    ((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).1 j).mono Set.inter_subset_right
  have hHom : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
        (E := fun q : S4 => TwistedMinus E q →L[ℝ] TwistedPlus E q) p
        ((S4TwistedClifford.twistedCliffordMinus E p (V p)).restrictScalars ℝ)) U :=
    ((S4TwistedCliffordSmooth.twisted_clifford_hom_smooth.2 E).comp hV).contMDiffOn
  let intoTarget (p : S4) : Bundle.TotalSpace TensorModel (TwistedPlus E) :=
    Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p
      (S4TwistedClifford.twistedCliffordMinus E p (V p) (minusColumn E a b j p))
  have hApplied : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ intoTarget U := by
    simpa only [intoTarget, ContinuousLinearMap.coe_restrictScalars'] using hHom.clm_bundle_apply hColumn
  let readout (q : Bundle.TotalSpace TensorModel (TwistedPlus E)) : Coordinates :=
    plusReadout E a b q.proj q.snd
  have hCoordinate : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      readout (Bundle.TotalSpace.proj ⁻¹' S4LocalTwistedCharts.plusBase E a b) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).1
  have hMaps : MapsTo intoTarget U (Bundle.TotalSpace.proj ⁻¹' S4LocalTwistedCharts.plusBase E a b) :=
    fun _ hp => hp.1
  change ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞ (readout ∘ intoTarget) U
  exact hCoordinate.comp hApplied hMaps

run_cmd recordBoundary "MINUS_ACTUAL_UNSCALED_AXIS_SMOOTH_END"

theorem actual_chiral_stereographic_clifford_coefficients_smooth :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4) (c : Bool),
      let U := S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' U;
      let B := Fin 2 × Fin 2;
      let C := EuclideanSpace ℂ B;
      let colsPlus := fun (j : B) (p : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let colsMinus := fun (j : B) (p : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let dual := fun (i : Fin 4) (x : E4) => (conformalFactor x ^ 2)⁻¹ • nativeTangent c x (basis i);
      let P := fun (i : Fin 4) (j : B) (x : E4) =>
        let p := sphereMap c x;
        (WithLp.toLp 2 (fun k : B => inner ℂ (colsMinus k p)
          (S4TwistedClifford.twistedCliffordPlus E p (dual i x) (colsPlus j p))) : C);
      let Q := fun (i : Fin 4) (j : B) (x : E4) =>
        let p := sphereMap c x;
        (WithLp.toLp 2 (fun k : B => inner ℂ (colsPlus k p)
          (S4TwistedClifford.twistedCliffordMinus E p (dual i x) (colsMinus j p))) : C);
      (∀ i : Fin 4, ∀ j : B, ContDiffOn ℝ ∞ (P i j) O) ∧
      (∀ i : Fin 4, ∀ j : B, ContDiffOn ℝ ∞ (Q i j) O) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c U O B C colsPlus colsMinus dual P Q
  have hU : IsOpen U :=
    (S4LocalTwistedCharts.plus_base_open E a b).inter
      (S4LocalTwistedCharts.minus_base_open E a b)
  have hChart : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ (sphereMap c) := sphereMap_smooth c ∞
  have hO : IsOpen O := hU.preimage hChart.continuous
  constructor
  · intro i j
    let F (p : S4) (v : TangentSpace (𝓡 4) p) : Coordinates :=
      WithLp.toLp 2 (fun k : Column => inner ℂ (colsMinus k p)
        (S4TwistedClifford.twistedCliffordPlus E p v (colsPlus j p)))
    change ContDiffOn ℝ ∞ (fun x => F (sphereMap c x) (dual i x)) O
    refine local_stereographic_direction_smooth c O hO i F ?_ ?_
    · intro p v r
      let f (w : TangentSpace (𝓡 4) p) := S4TwistedClifford.twistedCliffordPlus E p w (colsPlus j p)
      have hLine (z w : TangentSpace (𝓡 4) p) (s : ℝ) : f (z + s • w) = f z + s • f w := by
        simpa only [f, _root_.add_apply, _root_.smul_apply] using
          DFunLike.congr_fun (S4TwistedClifford.twisted_clifford_real_tangent_linearity.1 E p z w s)
            (colsPlus j p)
      change (WithLp.toLp 2 (fun k : Column => inner ℂ (colsMinus k p) (f (r • v))) : Coordinates) =
        r • (WithLp.toLp 2 (fun k : Column => inner ℂ (colsMinus k p) (f v)) : Coordinates)
      rw [affine_real_smul f hLine]
      exact unitary_coordinates_real_smul (fun k => colsMinus k p) r (f v)
    · intro V hV
      have hReadout : ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞ (fun p => F p (V p)) U :=
        plus_smoothed_axis_readout E a b V j hV
      have hMaps : MapsTo (sphereMap c) O U := fun _ hx => hx
      exact (hReadout.comp hChart.contMDiffOn hMaps).contDiffOn
  · intro i j
    let F (p : S4) (v : TangentSpace (𝓡 4) p) : Coordinates :=
      WithLp.toLp 2 (fun k : Column => inner ℂ (colsPlus k p)
        (S4TwistedClifford.twistedCliffordMinus E p v (colsMinus j p)))
    change ContDiffOn ℝ ∞ (fun x => F (sphereMap c x) (dual i x)) O
    refine local_stereographic_direction_smooth c O hO i F ?_ ?_
    · intro p v r
      let f (w : TangentSpace (𝓡 4) p) := S4TwistedClifford.twistedCliffordMinus E p w (colsMinus j p)
      have hLine (z w : TangentSpace (𝓡 4) p) (s : ℝ) : f (z + s • w) = f z + s • f w := by
        simpa only [f, _root_.add_apply, _root_.smul_apply] using
          DFunLike.congr_fun (S4TwistedClifford.twisted_clifford_real_tangent_linearity.2 E p z w s)
            (colsMinus j p)
      change (WithLp.toLp 2 (fun k : Column => inner ℂ (colsPlus k p) (f (r • v))) : Coordinates) =
        r • (WithLp.toLp 2 (fun k : Column => inner ℂ (colsPlus k p) (f v)) : Coordinates)
      rw [affine_real_smul f hLine]
      exact unitary_coordinates_real_smul (fun k => colsPlus k p) r (f v)
    · intro V hV
      have hReadout : ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞ (fun p => F p (V p)) U :=
        minus_smoothed_axis_readout E a b V j hV
      have hMaps : MapsTo (sphereMap c) O U := fun _ hx => hx
      exact (hReadout.comp hChart.contMDiffOn hMaps).contDiffOn

run_cmd recordBoundary "BOTH_ACTUAL_CLIFFORD_COEFFICIENT_COLUMNS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StereographicCliffordCoefficientSmoothness

set_option linter.ambiguousOpen false
