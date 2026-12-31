import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalExistingNativeFramesRealizeThePrescribedSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 MeasureTheory
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceWedgeReadsItsExactNativeAtlasCoefficients

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Coord := S4StereographicMetric.E4
private abbrev Fiber := ASDSectors.SU2Model
private abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → Coord → Matrix2
private abbrev standard := EuclideanSpace.basisFun (Fin 2) ℂ

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B914:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d33a5ab21065_B914_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private theorem constant_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (e : Trivialization Fiber (Bundle.TotalSpace.proj : Bundle.TotalSpace Fiber E.Fiber → Sphere))
    [MemTrivializationAtlas e] (v : Fiber) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fiber)) ∞
      (fun p => Bundle.TotalSpace.mk' Fiber p (e.symm p v)) e.baseSet := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hp).mpr
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fiber) ∞ (fun _ : Sphere => v) p := contMDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact congrArg Prod.snd (e.apply_mk_symm hq v)

private theorem standard_matrix_action (M : Matrix2) (i j : Fin 2) :
    (Matrix.toEuclideanLin M (standard j)) i = M i j := by
  rw [EuclideanSpace.basisFun_apply]
  change (M *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

private def curvature (C : OneForm) (i j : Fin 4) (x : Coord) : Matrix2 :=
  fderiv ℝ (C j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (C i) x (S4StereographicMetric.basis j) + C i x * C j x - C j x * C i x

private def squareValue (C : OneForm) (x : Coord) : ℂ :=
  (2 : ℂ) * Matrix.trace
    (curvature C 0 1 x * curvature C 2 3 x - curvature C 0 2 x * curvature C 1 3 x +
      curvature C 0 3 x * curvature C 1 2 x)

private theorem square_eq_on_open {D : Set Coord} {C C' : OneForm} (hD : IsOpen D)
    (hEq : ∀ i, EqOn (C i) (C' i) D) : EqOn (squareValue C) (squareValue C') D := by
  intro x hx
  have hDeriv (i : Fin 4) : fderiv ℝ (C i) x = fderiv ℝ (C' i) x :=
    ((hEq i).eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq
  have hCurv (i j : Fin 4) : curvature C i j x = curvature C' i j x := by
    unfold curvature
    rw [hDeriv i, hDeriv j, hEq i hx, hEq j hx]
  simp only [squareValue, hCurv]

run_cmd recordBoundary "ACTUAL_CONSTANT_COLUMNS_AND_CURVATURE_GERMS"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_reference_wedge_reads_its_exact_native_atlas_coefficients :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
let E4 := S4StereographicMetric.E4;
let Mat := Matrix (Fin 2) (Fin 2) ℂ;
let b := S4StereographicMetric.basis;
let σ := S4StereographicMetric.sphereMap;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let Smooth := fun (O : Set S4) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s i p)) O;
let Unitary := fun (O : Set S4) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let Γ := fun (s : Frame) (p : S4) (v : V p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let d := fun (i : Fin 4) (f : E4 → Mat) (x : E4) => fderiv ℝ f x (b i);
let curv := fun (C : Fin 4 → E4 → Mat) (i j : Fin 4) (x : E4) =>
  d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x;
let value := fun (C : Fin 4 → E4 → Mat) (x : E4) => (2 : ℂ) * Matrix.trace
  (curv C 0 1 x * curv C 2 3 x - curv C 0 2 x * curv C 1 3 x + curv C 0 3 x * curv C 1 2 x);
let F := ASDSectors.SU2Model;
let Sect := (x : S4) → E.Fiber x;
let z := fun p : S4 => ((p : S4StereographicMetric.E5) 3 : ℂ) +
  ((p : S4StereographicMetric.E5) 4 : ℂ) * Complex.I;
let O : Set S4 := {p : S4 | z p ≠ 0};
let ρ : Bool → OpenPartialHomeomorph S4 E4 := fun c =>
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
let weight := S4StereographicMetric.conformalDensity;
∀ (e : S4 → Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E.Fiber → S4))
  (a : S4 → Fin 2 → Fin 2 → (p : S4) → V p →L[ℝ] ℂ),
  let W := fun i => (e i).baseSet;
  let β : S4 → (p : S4) → V p →L[ℝ] Mat := fun i p =>
    ContinuousLinearMap.pi (fun j : Fin 2 => ContinuousLinearMap.pi (fun l : Fin 2 => a i j l p));
  let coord := fun (i : S4) (s : Sect) (p : S4) =>
    ((e i) (⟨p,s p⟩ : Bundle.TotalSpace F E.Fiber)).2;
  let frame := fun (i : S4) (j : Fin 2) (p : S4) =>
    (e i).symm p ((EuclideanSpace.basisFun (Fin 2) ℂ) j);
  let read := fun (N : E4 → S4) (i : S4) (j : Fin 4) (x : E4) =>
    β i (N x) (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b j));
  (∀ i, MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) →
  (∀ i p, p ∈ W i → ∀ v w : F,
    inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
    E.determinant p ![(e i).symm p v,(e i).symm p w] = v 0 * w 1 - v 1 * w 0) →
  (∀ i (s : Sect) p, p ∈ W i →
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
      (fun q => Bundle.TotalSpace.mk' F q (s q)) p →
    ∀ v : V p, ((e i) (⟨p,A s p v⟩ : Bundle.TotalSpace F E.Fiber)).2 =
      (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i s) p v) +
        Matrix.toEuclideanLin (β i p v) (coord i s p)) →
  (∀ i, Smooth (W i) (frame i) ∧ Unitary (W i) (frame i) ∧
    ∀ p ∈ W i, ∀ v : V p, Γ (frame i) p v = β i p v) ∧
  ∃ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
    (∀ (a₀ p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a₀).baseSet)
      (u : Fin 4 → V p), wedgeForm p u = wedge a₀ p hp u) ∧
    (∀ (p : S4) (u : Fin 4 → V p),
      wedgeForm p u = (S4OutwardRoundVolume.outwardRoundVolume p u : ℂ) * density p) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ density ∧ MeasureTheory.Integrable density μ ∧
    (∀ c i, IsOpen (σ c ⁻¹' W i) ∧
      (∀ j, ContDiffOn ℝ ∞ (read (σ c) i j) (σ c ⁻¹' W i)) ∧
      ∀ x, σ c x ∈ W i → value (read (σ c) i) x = weight x • density (σ c x)) ∧
    ∀ (L : Set E4) (N : E4 → S4) (i : S4) (c : Bool), IsOpen L →
      ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N L → MapsTo N L (W i ∩ O) →
      let q := (ρ c) ∘ N;
      ∀ x ∈ L, value (read N i) x =
        ((fderiv ℝ q x).det * weight (q x)) • density (N x)
:= by
  intro E A hA hC S4 V K wedge E4 Mat b σ μ Frame Smooth Unitary Γ d curv value F Sect z O ρ weight
    e a W β coord frame read hChart hUnit hCoordinate
  have hOpen (i : S4) : IsOpen (W i) := (e i).open_baseSet
  have hCoord (i : S4) (j : Fin 2) (p : S4) (hp : p ∈ W i) :
      coord i (frame i j) p = standard j :=
    congrArg Prod.snd ((e i).apply_mk_symm hp (standard j))
  have hSmooth (i : S4) : Smooth (W i) (frame i) := by
    let _ : MemTrivializationAtlas (e i) := (hChart i).1
    intro j
    exact constant_column_smooth E (e i) (standard j)
  let readVector (i p : S4) (v : E.Fiber p) : F :=
    ((e i) (⟨p,v⟩ : Bundle.TotalSpace F E.Fiber)).2
  have hReadVector (i p : S4) (hp : p ∈ W i) (j : Fin 2) (v : E.Fiber p) :
      inner ℂ (frame i j p) v = readVector i p v j := calc
    _ = inner ℂ (frame i j p) ((e i).symm p (readVector i p v)) :=
      congrArg (inner ℂ (frame i j p)) ((e i).symm_apply_apply_mk hp v).symm
    _ = inner ℂ (standard j) (readVector i p v) := (hUnit i p hp _ _).1
    _ = _ := EuclideanSpace.basisFun_inner (Fin 2) ℂ (readVector i p v) j
  have hFrame (i : S4) : Unitary (W i) (frame i) := by
    let _ : (e i).IsLinear ℂ := (hChart i).2
    intro p hp
    refine ⟨?_, ?_, ?_⟩
    · apply orthonormal_iff_ite.mpr
      intro j k
      exact (hUnit i p hp (standard j) (standard k)).1.trans
        (orthonormal_iff_ite.mp standard.orthonormal j k)
    · have hPair : ![frame i 0 p, frame i 1 p] = (fun j : Fin 2 => frame i j p) := by
        funext j
        fin_cases j <;> rfl
      rw [← hPair]
      have hDet := (hUnit i p hp (standard 0) (standard 1)).2
      simpa [frame, EuclideanSpace.basisFun_apply, PiLp.single_apply] using hDet
    · intro v
      have hs := congrArg ((e i).symmL ℂ p) (standard.sum_repr' (readVector i p v))
      simp only [map_sum, map_smul] at hs
      simp only [(e i).symmL_apply hp, EuclideanSpace.basisFun_inner] at hs
      have hReadInv : (e i).symm p (readVector i p v) = v := (e i).symm_apply_apply_mk hp v
      rw [hReadInv] at hs
      simpa only [hReadVector i p hp, frame] using hs
  have hΓ (i p : S4) (hp : p ∈ W i) (v : V p) : Γ (frame i) p v = β i p v := by
    ext l j
    have hDiff := (((hSmooth i j) p hp).contMDiffAt ((hOpen i).mem_nhds hp)).mdifferentiableAt (by simp)
    have hFormula := hCoordinate i (frame i j) p hp hDiff v
    have hGerm : coord i (frame i j) =ᶠ[𝓝 p] (fun _ : S4 => standard j) :=
      Filter.eventually_of_mem ((hOpen i).mem_nhds hp) (hCoord i j)
    have hDeriv :
        (show V p →L[ℝ] F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i (frame i j)) p) =
          (show V p →L[ℝ] F from mfderiv (𝓡 4) 𝓘(ℝ,F) (fun _ : S4 => standard j) p) :=
      hGerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,F))
    have hConst :
        (show V p →L[ℝ] F from mfderiv (𝓡 4) 𝓘(ℝ,F) (fun _ : S4 => standard j) p) = 0 :=
      mfderiv_const
    have hZero : (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i (frame i j)) p v) = 0 :=
      (DFunLike.congr_fun (hDeriv.trans hConst) v).trans (by rfl)
    rw [hZero, zero_add, hCoord i j p hp] at hFormula
    change inner ℂ (frame i l p) (A (frame i j) p v) = (β i p v) l j
    rw [hReadVector i p hp]
    exact (congrArg (fun y : F => y l) hFormula).trans (standard_matrix_action (β i p v) l j)
  run_tac liftM (recordBoundary "B892_SAME_CONSTANT_FRAME_CONNECTION_READS_LITERAL_BETA")
  refine ⟨fun i => ⟨hSmooth i, hFrame i, hΓ i⟩, ?_⟩
  obtain ⟨wedgeForm, density, hWedge, hDensity, _⟩ :=
    S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity.the_original_curvature_has_its_intrinsic_outward_heat_density
      E A hA hC
  obtain ⟨hDensitySmooth, hDensityInt, hStereoFrame⟩ :=
    OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame.the_original_intrinsic_wedge_density_reads_in_every_native_frame
      E A hA hC wedgeForm density hWedge hDensity
  have hStereo (c : Bool) (i : S4) : IsOpen (σ c ⁻¹' W i) ∧
      (∀ j, ContDiffOn ℝ ∞ (read (σ c) i j) (σ c ⁻¹' W i)) ∧
      ∀ x, σ c x ∈ W i → value (read (σ c) i) x = weight x • density (σ c x) := by
    let C : OneForm := fun j x => Γ (frame i) (σ c x) (S4StereographicMetric.nativeTangent c x (b j))
    obtain ⟨hDom, hCSmooth, hValue⟩ := hStereoFrame (W i) (frame i) c (hOpen i) (hSmooth i) (hFrame i)
    have hEq (j : Fin 4) : EqOn (read (σ c) i j) (C j) (σ c ⁻¹' W i) := by
      intro x hx
      exact (hΓ i (σ c x) hx (S4StereographicMetric.nativeTangent c x (b j))).symm
    refine ⟨hDom, fun j => (hCSmooth j).congr (hEq j), ?_⟩
    intro x hx
    exact (square_eq_on_open hDom hEq hx).trans (hValue x hx)
  run_tac liftM (recordBoundary "B768_AND_B909_INTRINSIC_WEDGE_AND_LITERAL_STEREOGRAPHIC_DENSITY")
  refine ⟨wedgeForm, density, hWedge, hDensity, hDensitySmooth, hDensityInt, hStereo, ?_⟩
  obtain ⟨_, _, _, hInverse, _, hPhysical⟩ :=
    OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts
  have hNative :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC
  have hβSmooth (i : S4) (l m : Fin 2) :
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
        (fun t : TangentBundle (𝓡 4) S4 => β i t.proj t.snd l m)
        ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹' (W i ∩ O)) := by
    have hs := hNative.1 (W i) (frame i) (hOpen i) (hSmooth i) l m
    apply (hs.mono (fun _ hp => hp.1)).congr
    intro t ht
    exact (congrArg (fun M : Mat => M l m) (hΓ i t.proj ht.1 t.snd)).symm
  intro L N i c hL hN hMap q
  have hPullRule :=
    (hPhysical Unit (fun _ => W i) (fun _ _ _ => (1 : Mat)) (fun _ => β i)
      (fun _ => hOpen i) (fun _ => hβSmooth i)
      (fun _ _ _ _ => contMDiffOn_const)
      (fun _ _ _ _ => ⟨one_mul _, one_mul _⟩)
      (by
        intro j k p _ v
        simp only [mfderiv_const, zero_apply, one_mul, mul_one, sub_self]
        rfl)).2.2
  let Dom := σ c ⁻¹' W i
  have hS : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (σ c) := S4StereographicMetric.sphereMap_smooth c ∞
  have hPointValue (x : E4) (hx : x ∈ L) : N x = σ c (q x) :=
    ((hInverse c (N x) (hMap hx).2).2.2.1).symm
  have hPoint : EqOn N (σ c ∘ q) L := fun x hx => hPointValue x hx
  have hQMap : MapsTo q L Dom := by
    intro x hx
    change σ c (q x) ∈ W i
    rw [← hPointValue x hx]
    exact (hMap hx).1
  have hQS : ContDiffOn ℝ ∞ q L := by
    intro x hx
    have hn := (hN x hx).contMDiffAt (hL.mem_nhds hx)
    exact ((hInverse c (N x) (hMap hx).2).2.2.2.comp x hn).contDiffAt.contDiffWithinAt
  let P : OneForm := fun j x => ∑ k : Fin 4, (fderiv ℝ q x (b j)) k • read (σ c) i k (q x)
  have hPull := hPullRule L Dom N (σ c) q () hL (hStereo c i).1 hN hS.contMDiffOn hQS hQMap hPoint
  have hPullEq (j : Fin 4) : EqOn (read N i j) (P j) L := fun x hx => hPull x hx j
  have hB845 :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      L Dom q (read (σ c) i) (fun _ => (1 : Mat)) (fun _ => (1 : Mat)) hL (hStereo c i).1
      hQMap hQS (hStereo c i).2.1 contDiffOn_const contDiffOn_const
      (fun _ _ => ⟨one_mul _, one_mul _⟩)
  let C : OneForm := fun j x => (1 : Mat) * P j x * 1 -
    fderiv ℝ (fun _ : E4 => (1 : Mat)) x (b j) * 1
  have hSame (j : Fin 4) : EqOn (read N i j) (C j) L := by
    intro x hx
    change read N i j x = (1 : Mat) * P j x * 1 - fderiv ℝ (fun _ : E4 => (1 : Mat)) x (b j) * 1
    simpa only [one_mul, mul_one, fderiv_const_apply, zero_apply, sub_zero]
      using hPullEq j hx
  run_tac liftM (recordBoundary "B905_TRUE_NATIVE_CHART_PULLBACK_AND_B845_SIGNED_DETERMINANT")
  intro x hx
  calc
    value (read N i) x = value C x := square_eq_on_open hL hSame hx
    _ = ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * value (read (σ c) i) (q x) :=
      hB845.2.2.2 x hx
    _ = _ := by
      rw [(hStereo c i).2.2 (q x) (hQMap hx), ← hPointValue x hx, Complex.real_smul, Complex.real_smul,
        Complex.ofReal_mul, mul_assoc]


run_cmd recordBoundary "INTRINSIC_AND_SIGNED_NATIVE_ATLAS_DENSITY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReferenceWedgeReadsItsExactNativeAtlasCoefficients
