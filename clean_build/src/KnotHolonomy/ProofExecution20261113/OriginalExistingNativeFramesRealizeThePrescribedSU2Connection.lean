import KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothCovariantDerivativeGlue
import KnotHolonomy.ProofExecution20261113.SameFundamentalCovariantDerivativeOverlap
import KnotHolonomy.ProofExecution20261113.SameFundamentalLocalChartCovariantDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalExistingNativeFramesRealizeThePrescribedSU2Connection

universe u v

open Filter

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B892:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B545_B546_B548_B842_PARENTS"

private abbrev S4 := S4StereographicMetric.S4
private abbrev Model := EuclideanSpace ℝ (Fin 4)
private abbrev Fiber := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev action (M : Mat) : Fiber →ₗ[ℂ] Fiber := Matrix.toEuclideanLin M
private abbrev Native := ASDSectors.NativeSU2Bundle.{u} S4
private abbrev NativeChart (E : Native) :=
  Trivialization Fiber (Bundle.TotalSpace.proj : Bundle.TotalSpace Fiber E.Fiber → S4)

private def matrixAssembly : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Mat :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem real_chart_linearity (E : Native) (e : NativeChart E) [e.IsLinear ℂ] :
    e.IsLinear ℝ := by
  constructor
  intro p hp
  let L := ((e.linearEquivAt ℂ p hp).toLinearMap).restrictScalars ℝ
  exact ⟨fun x y => L.map_add x y,fun r x => L.map_smul r x⟩

private def detPair (s t : Fiber) : ℂ := s 0 * t 1 - s 1 * t 0

private theorem innerTwo (s t : Fiber) :
    inner ℂ s t = star (s 0) * t 0 + star (s 1) * t 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply']
  rfl

private theorem innerDot (s t : Fiber) :
    inner ℂ s t = star (WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (s j) (t j) = star (s j) * t j
  exact RCLike.inner_apply' _ _

private theorem actionEntry (C : Mat) (s : Fiber) (j : Fin 2) :
    (action C s) j = C j 0 * s 0 + C j 1 * s 1 := by
  change (C *ᵥ WithLp.ofLp s) j = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem innerAdjoint (C : Mat) (s t : Fiber) :
    inner ℂ (action C s) t = inner ℂ s (action C.conjTranspose t) := by
  rw [innerDot, innerDot]
  change star (C *ᵥ WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t =
    star (WithLp.ofLp s) ⬝ᵥ (C.conjTranspose *ᵥ WithLp.ofLp t)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem skewInner (C : Mat) (hC : C.conjTranspose + C = 0) (s t ds dt : Fiber) :
    inner ℂ (ds + action C s) t + inner ℂ s (dt + action C t) =
      inner ℂ ds t + inner ℂ s dt := by
  have hAdj : C.conjTranspose = -C := by
    calc
      C.conjTranspose = C.conjTranspose + C - C := by abel
      _ = -C := by rw [hC, zero_sub]
  have hNeg : action (-C) t = -(action C t) := by
    unfold action
    rw [map_neg, LinearMap.neg_apply]
  rw [inner_add_left, inner_add_right, innerAdjoint, hAdj, hNeg, inner_neg_right]
  abel

private theorem traceZeroDet (C : Mat) (hC : Matrix.trace C = 0) (s t ds dt : Fiber) :
    detPair (ds + action C s) t + detPair s (dt + action C t) =
      detPair ds t + detPair s dt := by
  have hTrace (v w : Fiber) :
      detPair (action C v) w + detPair v (action C w) =
        Matrix.trace C * detPair v w := by
    simp only [detPair, actionEntry, Matrix.trace_fin_two]
    ring
  have hLeft (v w z : Fiber) :
      detPair (v + w) z = detPair v z + detPair w z := by
    simp only [detPair, PiLp.add_apply]
    ring
  have hRight (v w z : Fiber) :
      detPair v (w + z) = detPair v w + detPair v z := by
    simp only [detPair, PiLp.add_apply]
    ring
  rw [hLeft, hRight]
  calc
    _ = (detPair ds t + detPair s dt) +
        (detPair (action C s) t + detPair s (action C t)) := by abel
    _ = _ := by rw [hTrace, hC, zero_mul, add_zero]

private theorem derivativeInChart {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    (x : X) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : Model →L[ℝ] Y} :
    HasMFDerivAt 𝓘(ℝ, Model) 𝓘(ℝ, Y) f x L ↔
      ContinuousAt f x ∧
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, Model) x).symm) L (extChartAt 𝓘(ℝ, Model) x x) := by
  simp only [HasMFDerivAt, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp, ModelWithCorners.range_eq_univ,
    hasFDerivWithinAt_univ]
  rfl

private theorem chartPairDerivative {X : Type u} [TopologicalSpace X]
    [ChartedSpace Model X] [IsManifold 𝓘(ℝ, Model) ∞ X]
    (s t : X → Fiber) (x : X)
    (hs : MDifferentiableAt 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x)
    (ht : MDifferentiableAt 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x)
    (g k : X → ℂ)
    (hg : g =ᶠ[𝓝 x] fun y => inner ℂ (s y) (t y))
    (hk : k =ᶠ[𝓝 x] fun y => detPair (s y) (t y))
    (v : Model) :
    let ds : Fiber := (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x) v
    let dt : Fiber := (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x) v
    mvfderiv 𝓘(ℝ, Model) g x v = inner ℂ ds (t x) + inner ℂ (s x) dt ∧
    mvfderiv 𝓘(ℝ, Model) k x v = detPair ds (t x) + detPair (s x) dt := by
  let chart := extChartAt 𝓘(ℝ, Model) x
  let y := chart x
  let ds : Model →L[ℝ] Fiber := mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x
  let dt : Model →L[ℝ] Fiber := mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x
  let p (j : Fin 2) : Fiber →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  have hS : HasFDerivAt (s ∘ chart.symm) ds y := (derivativeInChart x |>.mp hs.hasMFDerivAt).2
  have hT : HasFDerivAt (t ∘ chart.symm) dt y := (derivativeInChart x |>.mp ht.hasMFDerivAt).2
  have hSCoordinate (j : Fin 2) :
      HasFDerivAt (fun z => s (chart.symm z) j) ((p j).comp ds) y :=
    (p j).hasFDerivAt.comp y hS
  have hTCoordinate (j : Fin 2) :
      HasFDerivAt (fun z => t (chart.symm z) j) ((p j).comp dt) y :=
    (p j).hasFDerivAt.comp y hT
  have hSConj (j : Fin 2) :
      HasFDerivAt (fun z => star (s (chart.symm z) j))
        (Complex.conjCLE.toContinuousLinearMap.comp ((p j).comp ds)) y :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y (hSCoordinate j)
  have hSContinuous (j : Fin 2) : ContinuousAt (fun z => s z j) x :=
    (p j).continuous.continuousAt.comp hs.continuousAt
  have hTContinuous (j : Fin 2) : ContinuousAt (fun z => t z j) x :=
    (p j).continuous.continuousAt.comp ht.continuousAt
  have hDetContinuous : ContinuousAt (fun z => detPair (s z) (t z)) x :=
    ((hSContinuous 0).mul (hTContinuous 1)).sub ((hSContinuous 1).mul (hTContinuous 0))
  have chartBack : chart.symm y = x := extChartAt_to_inv x
  constructor
  · have hF := ((hSConj 0).mul (hTCoordinate 0)).add ((hSConj 1).mul (hTCoordinate 1))
    have hEq :
        (fun z : Model => star (s (chart.symm z) 0) * t (chart.symm z) 0 +
          star (s (chart.symm z) 1) * t (chart.symm z) 1) =
          (fun z => inner ℂ (s z) (t z)) ∘ chart.symm := by
      funext z
      exact (innerTwo _ _).symm
    change HasFDerivAt (fun z : Model => star (s (chart.symm z) 0) * t (chart.symm z) 0 +
      star (s (chart.symm z) 1) * t (chart.symm z) 1) _ y at hF
    rw [hEq] at hF
    have hM := (derivativeInChart x).mpr ⟨hs.continuousAt.inner ht.continuousAt, hF⟩
    have hOriginal := hM.congr_of_eventuallyEq_abuse hg
    change (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) g x) v = inner ℂ (ds v) (t x) + inner ℂ (s x) (dt v)
    rw [hOriginal.mfderiv]
    change (star (s (chart.symm y) 0) * dt v 0 + t (chart.symm y) 0 * star (ds v 0)) +
      (star (s (chart.symm y) 1) * dt v 1 + t (chart.symm y) 1 * star (ds v 1)) = _
    simp only [chartBack, innerTwo]
    ring
  · have hF := ((hSCoordinate 0).mul (hTCoordinate 1)).sub
      ((hSCoordinate 1).mul (hTCoordinate 0))
    change HasFDerivAt ((fun z => detPair (s z) (t z)) ∘ chart.symm) _ y at hF
    have hM := (derivativeInChart x).mpr ⟨hDetContinuous, hF⟩
    have hOriginal := hM.congr_of_eventuallyEq_abuse hk
    change (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) k x) v = detPair (ds v) (t x) + detPair (s x) (dt v)
    rw [hOriginal.mfderiv]
    change (s (chart.symm y) 0 * dt v 1 + t (chart.symm y) 1 * ds v 0) -
      (s (chart.symm y) 1 * dt v 0 + t (chart.symm y) 0 * ds v 1) = _
    simp only [chartBack, detPair]
    ring

private theorem chartScalarProductDerivative (p : S4) (f : S4 → ℂ) (s : S4 → Fiber)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fiber) s p) :
    HasMFDerivAt (𝓡 4) 𝓘(ℝ, Fiber) (fun q => f q • s q) p
      (f p • mvfderiv (𝓡 4) s p + (mvfderiv (𝓡 4) f p).smulRight (s p)) := by
  let chart := extChartAt (𝓡 4) p
  let df : Model →L[ℝ] ℂ := mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p
  let ds : Model →L[ℝ] Fiber := mfderiv (𝓡 4) 𝓘(ℝ, Fiber) s p
  have hfChart : HasFDerivAt (f ∘ chart.symm) df (chart p) :=
    ((derivativeInChart p).mp hf.hasMFDerivAt).2
  have hsChart : HasFDerivAt (s ∘ chart.symm) ds (chart p) :=
    ((derivativeInChart p).mp hs.hasMFDerivAt).2
  have hBack : chart.symm (chart p) = p := extChartAt_to_inv p
  have hFC : (f ∘ chart.symm) (chart p) = f p := congrArg f hBack
  have hSC : (s ∘ chart.symm) (chart p) = s p := congrArg s hBack
  have hProduct := hfChart.smul hsChart
  rw [hFC,hSC] at hProduct
  exact (derivativeInChart p).mpr ⟨hf.continuousAt.smul hs.continuousAt,hProduct⟩

run_cmd recordBoundary "REAL_CHART_DIFFERENTIATION_AND_UNITARY_ALGEBRA"

theorem the_original_existing_native_frames_realize_the_prescribed_SU2_connection :
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S) (ι : Type v)
  (e : ι → Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E.Fiber → S))
  (indexAt : S → ι) (g : ι → ι → S → K)
  (a : ι → Fin 2 → Fin 2 → (x : S) → TangentSpace (𝓡 4) x →L[ℝ] ℂ),
  let V := fun i : ι => (e i).baseSet;
  let form := fun (i : ι) (x : S) (v : TangentSpace (𝓡 4) x) =>
    Matrix.of (fun j k : Fin 2 => a i j k x v);
  let Sect := (x : S) → E.Fiber x;
  let sm := fun (s : Sect) => ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
  let coord := fun (i : ι) (s : Sect) (p : S) =>
    ((e i) (⟨p,s p⟩ : Bundle.TotalSpace F E.Fiber)).2;
  (∀ x, x ∈ V (indexAt x)) →
  (∀ i, MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) →
  (∀ i p, p ∈ V i → ∀ v w : F,
    inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
    E.determinant p ![(e i).symm p v, (e i).symm p w] = v 0 * w 1 - v 1 * w 0) →
  (∀ i j p, p ∈ V i ∩ V j → ∀ v : F,
    ((e j) (⟨p,(e i).symm p v⟩ : Bundle.TotalSpace F E.Fiber)).2 =
      Matrix.toEuclideanLin (g i j p) v) →
  (∀ i j (l r : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun x => g i j x l r) (V i ∩ V j)) →
  (∀ i (j k : Fin 2), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞
    (fun x => (⟨x,a i j k x⟩ :
      Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun x : S => TangentSpace (𝓡 4) x →L[ℝ] ℂ))) (V i)) →
  (∀ i j p, p ∈ V i ∩ V j → ∀ v : TangentSpace (𝓡 4) p,
    Matrix.of (fun l r : Fin 2 => (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g i j x l r) p v)) =
      g i j p * form i p v - form j p v * g i j p) →
  (∀ i p, p ∈ V i → ∀ v : TangentSpace (𝓡 4) p,
    (form i p v).conjTranspose = -(form i p v) ∧ Matrix.trace (form i p v) = 0) →
  ∃ B : CovariantDerivative (𝓡 4) F E.Fiber,
    CovariantDerivative.ContMDiffCovariantDerivative B ∞ ∧
    (∀ i (s : Sect) p, p ∈ V i →
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (s q)) p →
      ∀ v : TangentSpace (𝓡 4) p,
        ((e i) (⟨p,B s p v⟩ : Bundle.TotalSpace F E.Fiber)).2 =
          (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i s) p v) +
          Matrix.toEuclideanLin (form i p v) (coord i s p)) ∧
    (∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → sm s →
      ∀ p (v : TangentSpace (𝓡 4) p),
        B (fun q => f q • s q) p v = f p • B s p v + mvfderiv (𝓡 4) f p v • s p) ∧
    ∀ (s t : Sect), sm s → sm t → ∀ p (v : TangentSpace (𝓡 4) p),
      (mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
        inner ℂ (B s p v) (t p) + inner ℂ (s p) (B t p v)) ∧
      (mvfderiv (𝓡 4) (fun q => E.determinant q ![s q,t q]) p v =
        E.determinant p ![B s p v,t p] + E.determinant p ![s p,B t p v]) := by
  intro S F E4 K E ι e indexAt g a V form Sect sm coord
    hCover hCharts hUnit hTransition hGSmooth hForms hEquation hLie
  let read (i : ι) (p : S) (z : E.Fiber p) : F :=
    ((e i) (⟨p,z⟩ : Bundle.TotalSpace F E.Fiber)).2
  let L (i : ι) (p : S) : TangentSpace (𝓡 4) p →L[ℝ] K :=
    matrixAssembly.comp (ContinuousLinearMap.pi (fun j => ContinuousLinearMap.pi (fun k => a i j k p)))
  have hOpen (i : ι) : IsOpen (V i) := (e i).open_baseSet
  have hInv (i : ι) (p : S) (hp : p ∈ V i) (z : E.Fiber p) :
      (e i).symm p (read i p z) = z := (e i).symm_apply_apply_mk hp z
  have hChange (i j : ι) (p : S) (hp : p ∈ V i ∩ V j) (z : E.Fiber p) :
      read j p z = action (g i j p) (read i p z) := by
    calc
      _ = read j p ((e i).symm p (read i p z)) := congrArg (read j p) (hInv i p hp.1 z).symm
      _ = _ := hTransition i j p hp (read i p z)
  have hCoordDiff (i : ι) (σ : Sect) (p : S) (hp : p ∈ V i)
      (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,F) (coord i σ) p := by
    let _ : MemTrivializationAtlas (e i) := (hCharts i).1
    exact ((e i).mdifferentiableAt_section_iff (𝓡 4) σ hp).mp hσ
  have hLocal (i : ι) :=
    let _ : MemTrivializationAtlas (e i) := (hCharts i).1
    let _ : (e i).IsLinear ℂ := (hCharts i).2
    let _ : (e i).IsLinear ℝ := real_chart_linearity E (e i)
    SameFundamentalLocalChartCovariantDerivative.same_fundamental_local_matrix_form_gives_smooth_covariant_derivative
      S E.Fiber (e i) (a i) (hForms i)
  let C (i : ι) : Sect → (p : S) → TangentSpace (𝓡 4) p →L[ℝ] E.Fiber p :=
    Classical.choose (hLocal i)
  have hCov (i : ι) : IsCovariantDerivativeOn F (C i) (V i) :=
    (Classical.choose_spec (hLocal i)).1
  have hSm (i : ι) : ContMDiffCovariantDerivativeOn F ∞ (C i) (V i) :=
    (Classical.choose_spec (hLocal i)).2.1
  have hValue (i : ι) (σ : Sect) (p : S) (hp : p ∈ V i)
      (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p) (w : TangentSpace (𝓡 4) p) :
      read i p (C i σ p w) = (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i σ) p w) +
        action (form i p w) (coord i σ p) :=
    (Classical.choose_spec (hLocal i)).2.2 σ p hp hσ w
  have hAgree (i j : ι) (σ : Sect) (p : S) (hi : p ∈ V i) (hj : p ∈ V j)
      (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p) : C i σ p = C j σ p := by
    let O := V i ∩ V j
    have hO : IsOpen O := (hOpen i).inter (hOpen j)
    have hp : p ∈ O := ⟨hi,hj⟩
    -- The difference of the two connections at p depends only on σ p.
    let τ : Sect := fun q => (e i).symm q (coord i σ p)
    have hτp : τ p = σ p := hInv i p hi (σ p)
    have hτCoord (q : S) (hq : q ∈ V i) : coord i τ q = coord i σ p := by
      have hPair := (e i).apply_mk_symm hq (coord i σ p)
      have hSecond := congrArg Prod.snd hPair
      exact hSecond
    have hτRight (q : S) (hq : q ∈ V i) :
        MDifferentiableAt (𝓡 4) 𝓘(ℝ,F) (coord i τ) q := by
      have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,F) (fun _ : S => coord i σ p) q :=
        mdifferentiableAt_const
      exact hc.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hOpen i).mem_nhds hq) hτCoord)
    have hτ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (τ q)) p := by
      let _ : MemTrivializationAtlas (e i) := (hCharts i).1
      exact ((e i).mdifferentiableAt_section_iff (𝓡 4) τ hi).mpr (hτRight p hi)
    have hEntry (l r : Fin 2) (q : S) (hq : q ∈ O) :
        MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g i j x l r) q :=
      ((hGSmooth i j l r).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
    have hEq :=
      SameFundamentalCovariantDerivativeOverlap.same_fundamental_transition_equation_gives_covariant_overlap
        S O (g i j) (L j) (L i) (coord j τ) (coord i τ)
        hO hEntry (fun q hq => hτRight q hq.1)
        (fun q hq => hChange i j q hq (τ q)) (fun q hq w => hEquation i j q hq w)
    have hEqualOnConstant : C i τ p = C j τ p := by
      apply ContinuousLinearMap.ext
      intro w
      have hr : read j p (C j τ p w) = read j p (C i τ p w) := by
        calc
          _ = (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord j τ) p w) +
              action (form j p w) (coord j τ p) := hValue j τ p hj hτ w
          _ = action (g i j p) ((show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i τ) p w) +
              action (form i p w) (coord i τ p)) := hEq.2 p hp w
          _ = action (g i j p) (read i p (C i τ p w)) :=
            congrArg (action (g i j p)) (hValue i τ p hi hτ w).symm
          _ = _ := (hChange i j p hp (C i τ p w)).symm
      simpa only [hInv j p hj] using congrArg ((e j).symm p) hr.symm
    have hCi : IsCovariantDerivativeOn F (C i) O := (hCov i).mono inter_subset_left
    have hCj : IsCovariantDerivativeOn F (C j) O := (hCov j).mono inter_subset_right
    apply sub_eq_zero.mp
    calc
      C i σ p - C j σ p = hCi.difference hCj p (σ p) := (hCi.difference_apply hCj hp hσ).symm
      _ = hCi.difference hCj p (τ p) :=
        congrArg (fun z : E.Fiber p => hCi.difference hCj p z) hτp.symm
      _ = C i τ p - C j τ p := hCi.difference_apply hCj hp hτ
      _ = 0 := sub_eq_zero.mpr hEqualOnConstant
  obtain ⟨B,hBSmooth,hBLocal⟩ :=
    SameFundamentalSmoothCovariantDerivativeGlue.same_fundamental_smooth_covariant_derivative_glues
      S E.Fiber ι V indexAt C hOpen hCover hCov hSm hAgree
  have hFormula (i : ι) (σ : Sect) (p : S) (hp : p ∈ V i)
      (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p) (w : TangentSpace (𝓡 4) p) :
      read i p (B σ p w) = (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i σ) p w) +
        action (form i p w) (coord i σ p) :=
    (congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] E.Fiber p => read i p (D w))
      (hBLocal i σ p hp hσ)).trans (hValue i σ p hp hσ w)
  refine ⟨B,hBSmooth,hFormula,?_,?_⟩
  · intro f σ hf hσ p w
    let i := indexAt p
    have hp : p ∈ V i := hCover p
    let _ : MemTrivializationAtlas (e i) := (hCharts i).1
    let _ : (e i).IsLinear ℂ := (hCharts i).2
    let τ : Sect := fun q => f q • σ q
    have hdσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p := hσ.mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f p := hf.mdifferentiableAt (by simp)
    have hProdEq : coord i τ =ᶠ[𝓝 p] fun q => f q • coord i σ q := by
      filter_upwards [(hOpen i).mem_nhds hp] with q hq
      exact ((e i).linearEquivAt ℂ q hq).map_smul (f q) (σ q)
    have hProd := (chartScalarProductDerivative p f (coord i σ) hdf
      (hCoordDiff i σ p hp hdσ)).congr_of_eventuallyEq_abuse hProdEq
    have hdτ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (τ q)) p :=
      ((e i).mdifferentiableAt_section_iff (𝓡 4) τ hp).mpr hProd.mdifferentiableAt
    let ds : F := mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i σ) p w
    let dt : F := mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i τ) p w
    let df : ℂ := mvfderiv (𝓡 4) f p w
    let M : K := form i p w
    have hD : dt = f p • ds + df • coord i σ p := DFunLike.congr_fun hProd.mfderiv w
    have hScale : action M (coord i τ p) = f p • action M (coord i σ p) :=
      (congrArg (action M) hProdEq.self_of_nhds).trans ((action M).map_smul (f p) (coord i σ p))
    let Lp := (e i).linearEquivAt ℂ p hp
    have hReadProduct :
        read i p (f p • B σ p w + df • σ p) =
          f p • read i p (B σ p w) + df • coord i σ p := by
      change Lp (f p • B σ p w + df • σ p) = f p • Lp (B σ p w) + df • Lp (σ p)
      rw [map_add,map_smul,map_smul]
    change B τ p w = f p • B σ p w + df • σ p
    apply Lp.injective
    change read i p (B τ p w) = read i p (f p • B σ p w + df • σ p)
    calc
      _ = dt + action M (coord i τ p) := hFormula i τ p hp hdτ w
      _ = (f p • ds + df • coord i σ p) + f p • action M (coord i σ p) :=
        congrArg₂ (fun x y : F => x + y) hD hScale
      _ = f p • (ds + action M (coord i σ p)) + df • coord i σ p := by
        rw [smul_add]
        exact add_right_comm _ _ _
      _ = f p • read i p (B σ p w) + df • coord i σ p :=
        congrArg (fun x : F => f p • x + df • coord i σ p) (hFormula i σ p hp hdσ w).symm
      _ = _ := hReadProduct.symm
  · intro σ τ hσ hτ p w
    let i := indexAt p
    have hp : p ∈ V i := hCover p
    let s := coord i σ
    let t := coord i τ
    have hdσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (σ q)) p := hσ.mdifferentiableAt (by simp)
    have hdτ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun q => Bundle.TotalSpace.mk' F q (τ q)) p := hτ.mdifferentiableAt (by simp)
    have hReadPair (q : S) (hq : q ∈ V i) (x y : E.Fiber q) :
        inner ℂ x y = inner ℂ (read i q x) (read i q y) ∧
          E.determinant q ![x,y] = detPair (read i q x) (read i q y) := by
      have h := hUnit i q hq (read i q x) (read i q y)
      simpa only [hInv i q hq,detPair] using h
    have hgermInner : (fun q => inner ℂ (σ q) (τ q)) =ᶠ[𝓝 p]
        fun q => inner ℂ (s q) (t q) := by
      filter_upwards [(hOpen i).mem_nhds hp] with q hq
      exact (hReadPair q hq (σ q) (τ q)).1
    have hgermDet : (fun q => E.determinant q ![σ q,τ q]) =ᶠ[𝓝 p]
        fun q => detPair (s q) (t q) := by
      filter_upwards [(hOpen i).mem_nhds hp] with q hq
      exact (hReadPair q hq (σ q) (τ q)).2
    obtain ⟨hInner,hDet⟩ := chartPairDerivative s t p
      (hCoordDiff i σ p hp hdσ) (hCoordDiff i τ p hp hdτ) _ _ hgermInner hgermDet w
    let ds : F := mfderiv (𝓡 4) 𝓘(ℝ,F) s p w
    let dt : F := mfderiv (𝓡 4) 𝓘(ℝ,F) t p w
    let M : K := form i p w
    have hS : read i p (B σ p w) = ds + action M (s p) := hFormula i σ p hp hdσ w
    have hT : read i p (B τ p w) = dt + action M (t p) := hFormula i τ p hp hdτ w
    have hSkew : M.conjTranspose + M = 0 := by
      rw [show M.conjTranspose = -M from (hLie i p hp w).1,neg_add_cancel]
    have hTrace : Matrix.trace M = 0 := (hLie i p hp w).2
    constructor
    · calc
        _ = inner ℂ ds (t p) + inner ℂ (s p) dt := hInner
        _ = inner ℂ (read i p (B σ p w)) (t p) + inner ℂ (s p) (read i p (B τ p w)) := by
          rw [hS,hT]
          exact (skewInner M hSkew (s p) (t p) ds dt).symm
        _ = _ :=
          congrArg₂ (fun x y : ℂ => x + y) (hReadPair p hp (B σ p w) (τ p)).1.symm
            (hReadPair p hp (σ p) (B τ p w)).1.symm
    · calc
        _ = detPair ds (t p) + detPair (s p) dt := hDet
        _ = detPair (read i p (B σ p w)) (t p) + detPair (s p) (read i p (B τ p w)) := by
          rw [hS,hT]
          exact (traceZeroDet M hTrace (s p) (t p) ds dt).symm
        _ = _ :=
          congrArg₂ (fun x y : ℂ => x + y) (hReadPair p hp (B σ p w) (τ p)).2.symm
            (hReadPair p hp (σ p) (B τ p w)).2.symm

run_cmd recordBoundary "SAME_NATIVE_CONNECTION_AND_THREE_COMPATIBILITY_LAWS"

end KnotHolonomy.ProofExecution20261113.OriginalExistingNativeFramesRealizeThePrescribedSU2Connection
