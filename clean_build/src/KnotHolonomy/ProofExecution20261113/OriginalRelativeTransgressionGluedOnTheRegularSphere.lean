import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeTransgressionGluedOnTheRegularSphere

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B906:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_79d99f2553b1_B906_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B906" then
    IO.FS.withFile "B906_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat
private abbrev Coefficients := Fin 4 → Fin 4 → Fin 4 → X → ℂ
private abbrev ThreeForm := X [⋀^Fin 3]→L[ℝ] ℂ
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (b i)

private abbrev skewDerivative (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x

private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x

private abbrev difference (A B : OneForm) (i : Fin 4) (x : X) : KMat := A i x - B i x

private abbrev covariant (P B : OneForm) (i j : Fin 4) (x : X) : KMat :=
  skewDerivative P i j x + B i x * P j x - P j x * B i x - B j x * P i x + P i x * B j x

private abbrev cyclicPoint (P : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) : KMat := P i * Q j k + P j * Q k i + P k * Q i j

private abbrev cyclic (P : OneForm) (Q : Fin 4 → Fin 4 → X → KMat)
    (i j k : Fin 4) (x : X) : KMat := cyclicPoint (fun i => P i x) (fun i j => Q i j x) i j k

private abbrev commForm (P : OneForm) (i j : Fin 4) (x : X) : KMat := P i x * P j x - P j x * P i x

private abbrev relative (P B : OneForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (2 • cyclic P (curvature B) i j k x + cyclic P (covariant P B) i j k x +
    (2 / 3 : ℂ) • cyclic P (commForm P) i j k x)

private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := (2 : ℂ) * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)

private abbrev signedForm (t : ThreeForm) : Fin 4 → ℂ :=
  ![t ![b 1,b 2,b 3],-t ![b 0,b 2,b 3],t ![b 0,b 1,b 3],-t ![b 0,b 1,b 2]]


private abbrev relativeValue (A B : OneForm) (x : X) (v : Fin 3 → X) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    (v 0 i * v 1 j * v 2 k) • relative (difference A B) B i j k x

private abbrev pull (q : X → X) (C : OneForm) (i : Fin 4) (x : X) : KMat :=
  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x)

private abbrev gauge (g h : X → KMat) (C : OneForm) (i : Fin 4) (x : X) : KMat :=
  g x * C i x * h x - dir i g x * h x

private def matrixMul : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mk₂ ℝ (fun A B : KMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem smoothMul {V : Set X} {f g : X → KMat}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) V := by
  have h : IsBoundedBilinearMap ℝ (fun p : KMat × KMat => p.1 * p.2) :=
    matrixMul.isBoundedBilinearMap
  exact h.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem smoothWedge {V : Set X} {C : OneForm} (hV : IsOpen V)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V) : ContDiffOn ℝ ∞ (wedgeDensity C) V := by
  have hd (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => dir i (C j) y) V :=
    ((hC j).fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have hF (i j : Fin 4) : ContDiffOn ℝ ∞ (curvature C i j) V :=
    (((hd i j).sub (hd j i)).add (smoothMul (hC i) (hC j))).sub (smoothMul (hC j) (hC i))
  let trace : KMat →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  have hTrace := trace.contDiff.comp_contDiffOn
    (((smoothMul (hF 0 1) (hF 2 3)).sub (smoothMul (hF 0 2) (hF 1 3))).add
      (smoothMul (hF 0 3) (hF 1 2)))
  exact contDiffOn_const.mul hTrace

private theorem wedgeGerm {D : Set X} {A B : OneForm} (hD : IsOpen D)
    (he : ∀ i, EqOn (A i) (B i) D) : EqOn (wedgeDensity A) (wedgeDensity B) D := by
  intro x hx
  have hd (i j : Fin 4) : dir i (A j) x = dir i (B j) x :=
    congrArg (fun L : X →L[ℝ] KMat => L (b i)) ((he j).eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq
  have hf (i j : Fin 4) : curvature A i j x = curvature B i j x := by
    dsimp only [curvature, skewDerivative]
    rw [hd i j, hd j i, he i hx, he j hx]
  simp only [wedgeDensity, hf]

private structure RelativeCalculus where
  form : OneForm → OneForm → X → ThreeForm
  value : ∀ A B x v, form A B x v = relativeValue A B x v
  signed : ∀ (D : Set X) (A B : OneForm), IsOpen D →
    (∀ i, ContDiffOn ℝ ∞ (A i) D ∧ ContDiffOn ℝ ∞ (B i) D) →
    (∀ i, ContDiffOn ℝ ∞ (fun x => signedForm (form A B x) i) D) ∧
      ∀ x ∈ D, (∑ i : Fin 4, dir i (fun y => signedForm (form A B y) i) x) =
        wedgeDensity A x - wedgeDensity B x
  germ : ∀ (D : Set X) (A B A' B' : OneForm), IsOpen D →
    (∀ i, EqOn (A i) (A' i) D ∧ EqOn (B i) (B' i) D) →
    EqOn (form A B) (form A' B') D
  naturality : ∀ (D V : Set X) (q : X → X) (A B : OneForm) (g h : X → KMat),
    IsOpen D → IsOpen V → MapsTo q D V → ContDiffOn ℝ ∞ q D →
    (∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
    ContDiffOn ℝ ∞ g D → ContDiffOn ℝ ∞ h D →
    (∀ x ∈ D, g x * h x = 1 ∧ h x * g x = 1) →
    ∀ x ∈ D, ∀ v : Fin 3 → X,
      form (gauge g h (pull q A)) (gauge g h (pull q B)) x v =
        form A B (q x) (fun i => fderiv ℝ q x (v i))

private def originalCalculus : RelativeCalculus := by
  let h :=
    OriginalRelativeThreeFormIsNaturalForActualChartChanges.the_original_relative_three_form_is_natural_for_actual_chart_changes
  let hs := Classical.choose_spec h
  exact ⟨Classical.choose h, hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private theorem compareChart (T : RelativeCalculus)
    {D V : Set X} {q : X → X} {A B A' B' : OneForm} {g h : X → KMat}
    (hD : IsOpen D) (hV : IsOpen V) (hMap : MapsTo q D V) (hq : ContDiffOn ℝ ∞ q D)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hg : ContDiffOn ℝ ∞ g D) (hh : ContDiffOn ℝ ∞ h D)
    (hInv : ∀ x ∈ D, g x * h x = 1 ∧ h x * g x = 1)
    (hEq : ∀ i, EqOn (A' i) (gauge g h (pull q A) i) D ∧
      EqOn (B' i) (gauge g h (pull q B) i) D) (x : X) (hx : x ∈ D) :
    (T.form A' B' x = (T.form A B (q x)).compContinuousLinearMap (fderiv ℝ q x)) ∧
      wedgeDensity A' x = (fderiv ℝ q x).det • wedgeDensity A (q x) ∧
      wedgeDensity B' x = (fderiv ℝ q x).det • wedgeDensity B (q x) := by
  have hW (C : OneForm) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V) :
      wedgeDensity (gauge g h (pull q C)) x = (fderiv ℝ q x).det • wedgeDensity C (q x) := by
    have he :=
      (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
        D V q C g h hD hV hMap hq hC hg hh hInv).2.2.2 x hx
    rw [Complex.real_smul]
    exact he
  refine ⟨?_, (wedgeGerm hD (fun i => (hEq i).1) hx).trans (hW A (fun i => (hAB i).1)),
    (wedgeGerm hD (fun i => (hEq i).2) hx).trans (hW B (fun i => (hAB i).2))⟩
  rw [T.germ D A' B' _ _ hD hEq hx]
  apply ContinuousAlternatingMap.ext
  intro v
  exact T.naturality D V q A B g h hD hV hMap hq hAB hg hh hInv x hx v

private theorem gauge_one (C : OneForm) (i : Fin 4) (x : X) :
    gauge (fun _ => (1 : KMat)) (fun _ => 1) C i x = C i x := by
  simp [gauge, dir]

private theorem pull_id (C : OneForm) (i : Fin 4) (x : X) : pull id C i x = C i x := by
  simp [pull, fderiv_id, b, PiLp.single_apply]

private theorem comparePull (T : RelativeCalculus)
    {D V : Set X} {q : X → X} {A B A' B' : OneForm}
    (hD : IsOpen D) (hV : IsOpen V) (hMap : MapsTo q D V) (hq : ContDiffOn ℝ ∞ q D)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hEq : ∀ i, EqOn (A' i) (pull q A i) D ∧ EqOn (B' i) (pull q B i) D) (x : X) (hx : x ∈ D) :
    (T.form A' B' x = (T.form A B (q x)).compContinuousLinearMap (fderiv ℝ q x)) ∧
      wedgeDensity A' x = (fderiv ℝ q x).det • wedgeDensity A (q x) ∧
      wedgeDensity B' x = (fderiv ℝ q x).det • wedgeDensity B (q x) := by
  apply compareChart T (g := fun _ => 1) (h := fun _ => 1)
    hD hV hMap hq hAB contDiffOn_const contDiffOn_const (fun _ _ => by simp) _ x hx
  intro i
  exact ⟨fun y hy => (hEq i).1 hy |>.trans (gauge_one _ _ _).symm,
    fun y hy => (hEq i).2 hy |>.trans (gauge_one _ _ _).symm⟩

run_cmd recordBoundary "EXACT_RELATIVE_AND_BOTH_CURVATURE_PULLBACKS"



private abbrev S := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Vec (p : S) := TangentSpace (𝓡 4) p
private abbrev native (ι : Type u) := ι → (p : S) → Vec p →L[ℝ] KMat
private abbrev regularPlane : Set X := {x | (x 2 : ℂ) + (x 3 : ℂ) * Complex.I ≠ 0}
private abbrev regularSphere : Set S := {p | ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I ≠ 0}
private abbrev J := S4StereographicTransitionPositive.transition
private abbrev σ := S4StereographicMetric.sphereMap
private abbrev ρ (c : Bool) : OpenPartialHomeomorph S X :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH
private abbrev weight := S4StereographicMetric.conformalDensity

private abbrev read {ι : Type u} (A : native ι) (N : X → S) (i : ι) : OneForm :=
  fun j x => A i (N x) ((mfderiv 𝓘(ℝ,X) (𝓡 4) N x) (b j))

private abbrev smoothNative {ι : Type u} (U : ι → Set S) (A : native ι) : Prop := ∀ i l m,
  ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
    (fun t : TangentBundle (𝓡 4) S => A i t.proj t.snd l m)
    ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (U i ∩ regularSphere))

private abbrev nativeLaw {ι : Type u} (U : ι → Set S) (g : ι → ι → S → KMat)
    (A : native ι) : Prop :=
  ∀ i j p, p ∈ (U i ∩ U j) ∩ regularSphere → ∀ v : Vec p,
    Matrix.of (fun l m : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q l m) p v)) =
      g i j p * A i p v - A j p v * g i j p

private structure Geometry : Prop where
  planeOpen : IsOpen regularPlane
  sphereOpen : IsOpen regularSphere
  preimage : ∀ c, σ c ⁻¹' regularSphere = regularPlane
  readPoint : ∀ c p, p ∈ regularSphere →
    p ∈ (ρ c).source ∧ ρ c p ∈ regularPlane ∧ σ c (ρ c p) = p ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, X) ∞ (ρ c) p
  transitionSmooth : ContDiffOn ℝ ∞ J regularPlane
  transitionMaps : MapsTo J regularPlane regularPlane
  transitionPoint : ∀ x ∈ regularPlane, σ false x = σ true (J x) ∧
    0 < (fderiv ℝ J x).det ∧ 0 < weight x ∧
    weight x = (fderiv ℝ J x).det * weight (J x)

private theorem actualGeometry : Geometry := by
  have geom := OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}
  obtain ⟨hO4, hO, hPre, hRead, ⟨hJ, hJMap, hPoint⟩, _⟩ := geom
  exact ⟨hO4, hO, hPre, hRead, hJ, hJMap, hPoint⟩

private theorem rightStereo (c : Bool) (x : X) : ρ c (σ c x) = x := by
  have h := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · change RoundS4CyclicGeometry.chartZeroOPH (σ false x) = x
    exact (congrArg (fun p : S => RoundS4CyclicGeometry.chartZeroOPH p)
      (congrFun h.1 x).symm).trans (RoundS4CyclicGeometry.chartZero_inverse x)
  · change RoundS4CyclicGeometry.chartInfinityOPH (σ true x) = x
    exact (congrArg (fun p : S => RoundS4CyclicGeometry.chartInfinityOPH p)
      (congrFun h.2.1 x).symm).trans (RoundS4CyclicGeometry.chartInfinity_inverse x)

private theorem stereoSmooth (c : Bool) (D : Set X) :
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ (σ c) D :=
  (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffOn

private theorem posWeight (x : X) : 0 < weight x :=
  pow_pos (S4StereographicMetric.conformalFactor_positive x) 4

private theorem smoothWeight : ContDiff ℝ ∞ weight := by
  have hDen : ContDiff ℝ ∞ S4StereographicMetric.denominator :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hNonzero (x : X) : S4StereographicMetric.denominator x ≠ 0 := by
    unfold S4StereographicMetric.denominator
    positivity
  exact (contDiff_const.div hDen hNonzero).pow 4

private structure ReadLaws {ι : Type u} (U : ι → Set S) (g : ι → ι → S → KMat)
    (A : native ι) : Prop where
  smooth : ∀ (D : Set X) (N : X → S) (i : ι), IsOpen D →
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D → MapsTo N D (U i ∩ regularSphere) →
    ∀ l, ContDiffOn ℝ ∞ (read A N i l) D
  overlap : ∀ (D : Set X) (N : X → S) (i j : ι), IsOpen D →
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D → MapsTo N D ((U i ∩ U j) ∩ regularSphere) →
    ContDiffOn ℝ ∞ (g i j ∘ N) D ∧ ContDiffOn ℝ ∞ (g j i ∘ N) D ∧
    (∀ x ∈ D, (g i j ∘ N) x * (g j i ∘ N) x = 1 ∧ (g j i ∘ N) x * (g i j ∘ N) x = 1) ∧
    ∀ x ∈ D, ∀ l, read A N j l x = gauge (g i j ∘ N) (g j i ∘ N) (read A N i) l x
  pulled : ∀ (D V : Set X) (N P : X → S) (q : X → X) (i : ι), IsOpen D → IsOpen V →
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D → ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ P V →
    ContDiffOn ℝ ∞ q D → MapsTo q D V → EqOn N (P ∘ q) D →
    ∀ x ∈ D, ∀ l, read A N i l x = pull q (read A P i) l x

private theorem actualRead {ι : Type u} (U : ι → Set S) (g : ι → ι → S → KMat) (A : native ι)
    (hOpen : ∀ i, IsOpen (U i)) (hSmooth : smoothNative U A)
    (hg : ∀ i j l m, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p l m) (U i ∩ U j))
    (hInv : ∀ i j p, p ∈ U i ∩ U j → g i j p * g j i p = 1 ∧ g j i p * g i j p = 1)
    (hLaw : nativeLaw U g A) : ReadLaws U g A := by
  have h := OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{u}
  have hh := h.2.2.2.2.2 ι U g A hOpen hSmooth hg hInv hLaw
  exact ⟨hh.1, hh.2.1, hh.2.2⟩

run_cmd recordBoundary "ACTUAL_NATIVE_PHYSICAL_READBACK_AND_WEIGHT"

private abbrev window {ι : Type u} (U : ι → Set S) (c : Bool) (i : ι) :=
  σ c ⁻¹' (U i ∩ regularSphere)

private theorem windowOpen {ι : Type u} {U : ι → Set S} (hU : ∀ i, IsOpen (U i))
    (c : Bool) (i : ι) : IsOpen (window U c i) :=
  ((hU i).inter actualGeometry.sphereOpen).preimage
    (S4StereographicMetric.sphereMap_smooth c ∞).continuous

private theorem inPlane {ι : Type u} {U : ι → Set S} {c : Bool} {i : ι} {x : X}
    (h : x ∈ window U c i) : x ∈ regularPlane := by
  rw [← actualGeometry.preimage c]
  exact h.2

private theorem inSphere (c : Bool) {x : X} (hx : x ∈ regularPlane) : σ c x ∈ regularSphere := by
  change x ∈ σ c ⁻¹' regularSphere
  rwa [actualGeometry.preimage c]

private theorem readOnWindow {ι : Type u} {U : ι → Set S} {g : ι → ι → S → KMat}
    {A B : native ι} (hU : ∀ i, IsOpen (U i)) (hA : ReadLaws U g A) (hB : ReadLaws U g B)
    (c : Bool) (i : ι) :
    ∀ l, ContDiffOn ℝ ∞ (read A (σ c) i l) (window U c i) ∧
      ContDiffOn ℝ ∞ (read B (σ c) i l) (window U c i) := by
  intro l
  have hD := windowOpen hU c i
  have hN := stereoSmooth c (window U c i)
  exact ⟨hA.smooth _ _ i hD hN (fun _ hx => hx) l, hB.smooth _ _ i hD hN (fun _ hx => hx) l⟩

private theorem sameLabelOverlap (T : RelativeCalculus)
    {ι : Type u} {U : ι → Set S} {g : ι → ι → S → KMat} {A B : native ι}
    (hU : ∀ i, IsOpen (U i)) (hA : ReadLaws U g A) (hB : ReadLaws U g B)
    (c : Bool) (i j : ι) (x : X) (hi : x ∈ window U c i) (hj : x ∈ window U c j) :
    T.form (read A (σ c) j) (read B (σ c) j) x = T.form (read A (σ c) i) (read B (σ c) i) x ∧
      wedgeDensity (read A (σ c) j) x = wedgeDensity (read A (σ c) i) x ∧
      wedgeDensity (read B (σ c) j) x = wedgeDensity (read B (σ c) i) x := by
  let D := window U c i ∩ window U c j
  have hD := (windowOpen hU c i).inter (windowOpen hU c j)
  have hV := windowOpen hU c i
  have hN := stereoSmooth c D
  have hMap : MapsTo (σ c) D ((U i ∩ U j) ∩ regularSphere) := by
    intro y hy
    exact ⟨⟨hy.1.1, hy.2.1⟩, hy.1.2⟩
  have hGA := hA.overlap D (σ c) i j hD hN hMap
  have hGB := hB.overlap D (σ c) i j hD hN hMap
  have hEq (l : Fin 4) :
      EqOn (read A (σ c) j l) (gauge (g i j ∘ σ c) (g j i ∘ σ c) (pull id (read A (σ c) i)) l) D ∧
      EqOn (read B (σ c) j l) (gauge (g i j ∘ σ c) (g j i ∘ σ c) (pull id (read B (σ c) i)) l) D := by
    constructor
    · intro y hy
      simpa only [gauge, pull_id] using hGA.2.2.2 y hy l
    · intro y hy
      simpa only [gauge, pull_id] using hGB.2.2.2 y hy l
  have he := compareChart T hD hV (q := id) (fun _ hy => hy.1) contDiffOn_id
    (readOnWindow hU hA hB c i) hGA.1 hGA.2.1 hGA.2.2.1 hEq x (show x ∈ D from ⟨hi,hj⟩)
  have hd : (fderiv ℝ (id : X → X) x).det = 1 := by
    rw [fderiv_id]
    exact LinearMap.det_id
  refine ⟨?_, ?_, ?_⟩
  · rw [he.1]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_id,
      Function.comp_def, ContinuousLinearMap.id_apply, id_eq]
  · simpa only [hd, one_smul, id_eq] using he.2.1
  · simpa only [hd, one_smul, id_eq] using he.2.2

private theorem actualStereoChange (T : RelativeCalculus)
    {ι : Type u} {U : ι → Set S} {g : ι → ι → S → KMat} {A B : native ι}
    (hU : ∀ i, IsOpen (U i)) (hA : ReadLaws U g A) (hB : ReadLaws U g B)
    (i : ι) (x : X) (hx : x ∈ window U false i) :
    T.form (read A (σ false) i) (read B (σ false) i) x =
      (T.form (read A (σ true) i) (read B (σ true) i) (J x)).compContinuousLinearMap (fderiv ℝ J x) ∧
    wedgeDensity (read A (σ false) i) x = (fderiv ℝ J x).det • wedgeDensity (read A (σ true) i) (J x) ∧
    wedgeDensity (read B (σ false) i) x = (fderiv ℝ J x).det • wedgeDensity (read B (σ true) i) (J x) := by
  let D := window U false i
  let V := window U true i
  have hD : IsOpen D := windowOpen hU false i
  have hV : IsOpen V := windowOpen hU true i
  have hSub : D ⊆ regularPlane := fun _ hy => inPlane hy
  have hq : ContDiffOn ℝ ∞ J D := actualGeometry.transitionSmooth.mono hSub
  have hN : EqOn (σ false) (σ true ∘ J) D := fun y hy => (actualGeometry.transitionPoint y (hSub hy)).1
  have hMap : MapsTo J D V := by
    intro y hy
    change σ true (J y) ∈ U i ∩ regularSphere
    have he : σ false y = σ true (J y) := hN hy
    rw [← he]
    exact hy
  have hReadA := hA.pulled D V (σ false) (σ true) J i hD hV
    (stereoSmooth false D) (stereoSmooth true V) hq hMap hN
  have hReadB := hB.pulled D V (σ false) (σ true) J i hD hV
    (stereoSmooth false D) (stereoSmooth true V) hq hMap hN
  exact comparePull T hD hV hMap hq (readOnWindow hU hA hB true i)
    (fun l => ⟨fun y hy => hReadA y hy l, fun y hy => hReadB y hy l⟩) x hx

private theorem actualPhysicalChange (T : RelativeCalculus)
    {ι : Type u} {U : ι → Set S} {g : ι → ι → S → KMat} {A B : native ι}
    (hU : ∀ i, IsOpen (U i)) (hA : ReadLaws U g A) (hB : ReadLaws U g B)
    {D : Set X} {N : X → S} {i : ι} (c : Bool) (hD : IsOpen D)
    (hN : ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D) (hMap : MapsTo N D (U i ∩ regularSphere)) :
    let q := (ρ c) ∘ N
    MapsTo q D (window U c i) ∧ EqOn N (σ c ∘ q) D ∧
    ∀ x ∈ D, T.form (read A N i) (read B N i) x =
      (T.form (read A (σ c) i) (read B (σ c) i) (q x)).compContinuousLinearMap (fderiv ℝ q x) ∧
    wedgeDensity (read A N i) x = (fderiv ℝ q x).det • wedgeDensity (read A (σ c) i) (q x) ∧
    wedgeDensity (read B N i) x = (fderiv ℝ q x).det • wedgeDensity (read B (σ c) i) (q x) := by
  intro q
  let V := window U c i
  have hV : IsOpen V := windowOpen hU c i
  have hRho : ContMDiffOn (𝓡 4) 𝓘(ℝ,X) ∞ (ρ c) regularSphere :=
    fun p hp => (actualGeometry.readPoint c p hp).2.2.2.contMDiffWithinAt
  have hq : ContDiffOn ℝ ∞ q D := (hRho.comp hN (fun x hx => (hMap hx).2)).contDiffOn
  have hEq : EqOn N (σ c ∘ q) D :=
    fun x hx => (actualGeometry.readPoint c (N x) (hMap hx).2).2.2.1.symm
  have hQMap : MapsTo q D V := by
    intro x hx
    change σ c (q x) ∈ U i ∩ regularSphere
    have he : N x = σ c (q x) := hEq hx
    rw [← he]
    exact hMap hx
  have hReadA := hA.pulled D V N (σ c) q i hD hV hN (stereoSmooth c V) hq hQMap hEq
  have hReadB := hB.pulled D V N (σ c) q i hD hV hN (stereoSmooth c V) hq hQMap hEq
  refine ⟨hQMap, hEq, ?_⟩
  intro x hx
  exact comparePull T hD hV hQMap hq (readOnWindow hU hA hB c i)
    (fun l => ⟨fun y hy => hReadA y hy l, fun y hy => hReadB y hy l⟩) x hx

run_cmd recordBoundary "ACTUAL_OVERLAP_STEREOGRAPHIC_AND_ARBITRARY_PHYSICAL_COMPARISONS"


private abbrev normalized (C : OneForm) (x : X) : ℂ := (weight x)⁻¹ • wedgeDensity C x

private theorem weight_normalized (C : OneForm) (x : X) :
    weight x • normalized C x = wedgeDensity C x := by
  rw [normalized, smul_smul, mul_inv_cancel₀ (ne_of_gt (posWeight x)), one_smul]

private theorem smoothNormalized {V : Set X} {C : OneForm} (hV : IsOpen V)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V) :
    ContDiffOn ℝ ∞ (normalized C) V :=
  (smoothWeight.contDiffOn.inv (fun x _ => ne_of_gt (posWeight x))).smul (smoothWedge hV hC)

private theorem smoothFromFalseChart {ι : Type u} {U : ι → Set S} {C : ι → OneForm} {f : S → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hCover : ∀ p ∈ regularSphere, ∃ i, p ∈ U i)
    (hC : ∀ i l, ContDiffOn ℝ ∞ (C i l) (window U false i))
    (he : ∀ i, EqOn f (fun p => normalized (C i) (ρ false p)) (U i ∩ regularSphere)) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ f regularSphere := by
  intro p hp
  obtain ⟨i, hi⟩ := hCover p hp
  have hp' : p ∈ U i ∩ regularSphere := ⟨hi,hp⟩
  have hWindow : ρ false p ∈ window U false i := by
    change σ false (ρ false p) ∈ U i ∩ regularSphere
    rw [(actualGeometry.readPoint false p hp).2.2.1]
    exact hp'
  have hLoc := (smoothNormalized (windowOpen hU false i) (hC i)).contDiffAt
    ((windowOpen hU false i).mem_nhds hWindow)
  have hComp := hLoc.contMDiffAt.comp p (actualGeometry.readPoint false p hp).2.2.2
  exact (hComp.congr_of_eventuallyEq
    ((he i).eventuallyEq_of_mem (((hU i).inter actualGeometry.sphereOpen).mem_nhds hp'))).contMDiffWithinAt

run_cmd recordBoundary "POSITIVE_ORIGINAL_DENSITY_SMOOTH_IN_FALSE_CHART"


theorem the_original_relative_transgression_glues_on_the_regular_sphere :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  da A i j x + A i x * A j x - A j x * A i x;
let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  A i x * A j x - A j x * A i x;
let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
    - B j x * a A B i x + a A B i x * B j x;
let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (2 • cyc (a A B) (F B) i j k x +
    cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
let Signed := fun (Tform : E4 [⋀^Fin 3]→L[ℝ] ℂ) =>
  (![Tform ![b 1,b 2,b 3],-Tform ![b 0,b 2,b 3],Tform ![b 0,b 1,b 3],
    -Tform ![b 0,b 1,b 2]] : Fin 4 → ℂ);
let S := S4StereographicMetric.S4;
let E5 := S4StereographicMetric.E5;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Form := E4 [⋀^Fin 3]→L[ℝ] ℂ;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun p : S => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let O₄ : Set E4 := {x | z4 x ≠ 0};
let O : Set S := {p | z5 p ≠ 0};
let J := S4StereographicTransitionPositive.transition;
let σ := S4StereographicMetric.sphereMap;
let ρ : Bool → OpenPartialHomeomorph S E4 := fun c =>
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
let weight := S4StereographicMetric.conformalDensity;
let relative := fun (A B : OneForm) (x : E4) (v : Fin 3 → E4) =>
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((v 0 i) * (v 1 j) * (v 2 k)) • T A B i j k x;
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K)
  (A B : ι → (p : S) → Vec p →L[ℝ] K),
  let read := fun (C : ι → (p : S) → Vec p →L[ℝ] K)
    (N : E4 → S) (i : ι) (j : Fin 4) (x : E4) =>
    C i (N x) ((mfderiv 𝓘(ℝ,E4) (𝓡 4) N x) (b j));
  let sm := fun (C : ι → (p : S) → Vec p →L[ℝ] K) => ∀ i l m,
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S => C i t.proj t.snd l m)
      ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (U i ∩ O));
  let law := fun (C : ι → (p : S) → Vec p →L[ℝ] K) =>
    ∀ i j p, p ∈ (U i ∩ U j) ∩ O → ∀ v : Vec p,
      Matrix.of (fun l m : Fin 2 =>
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q l m) p v)) =
        g i j p * C i p v - C j p v * g i j p;
  (∀ i, IsOpen (U i)) → (∀ p ∈ O, ∃ i, p ∈ U i) →
  (∀ i j l m, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p l m) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p * g j i p = 1 ∧ g j i p * g i j p = 1) →
  sm A → sm B → law A → law B →
  ∃ (Tg : Bool → E4 → Form) (fA fB : S → ℂ),
    (∀ c x, x ∉ O₄ → Tg c x = 0) ∧
    (∀ p, p ∉ O → fA p = 0 ∧ fB p = 0) ∧
    (∀ c l, ContDiffOn ℝ ∞ (fun x => Signed (Tg c x) l) O₄) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fA O ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fB O ∧
    (∀ x ∈ O₄, ∀ v : Fin 3 → E4, Tg false x v =
      Tg true (J x) (fun l => fderiv ℝ J x (v l))) ∧
    (∀ c x, x ∈ O₄ →
      (∑ l : Fin 4, dc l (fun y => Signed (Tg c y) l) x) =
        weight x • (fA (σ c x) - fB (σ c x))) ∧
    (∀ c i x, x ∈ O₄ → σ c x ∈ U i →
      (∀ v : Fin 3 → E4, Tg c x v = relative (read A (σ c) i) (read B (σ c) i) x v) ∧
      wedge (read A (σ c) i) x = weight x • fA (σ c x) ∧
      wedge (read B (σ c) i) x = weight x • fB (σ c x)) ∧
    ∀ (D : Set E4) (N : E4 → S) (i : ι) (c : Bool), IsOpen D →
      ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D → MapsTo N D (U i ∩ O) →
      let q := (ρ c) ∘ N;
      ∀ x ∈ D, ∀ v : Fin 3 → E4,
        relative (read A N i) (read B N i) x v =
          Tg c (q x) (fun l => fderiv ℝ q x (v l)) ∧
        wedge (read A N i) x =
          ((fderiv ℝ q x).det * weight (q x)) • fA (N x) ∧
        wedge (read B N i) x =
          ((fderiv ℝ q x).det * weight (q x)) • fB (N x) := by
  intro E4 K OneForm basis d dc da F cyc sq diff Da T wedge Signed S E5 Vec Form z4 z5 O₄ O Jmap σmap ρmap w
    relativeExpr ι U g A B readExpr sm law hOpen hCover hg hInv hSmA hSmB hLawA hLawB
  classical
  let Tcalc := originalCalculus
  have hReadA := actualRead U g A hOpen hSmA hg hInv hLawA
  have hReadB := actualRead U g B hOpen hSmB hg hInv hLawB
  let pick (p : S) (hp : p ∈ regularSphere) : ι := (hCover p hp).choose
  have hPick (p : S) (hp : p ∈ regularSphere) : p ∈ U (pick p hp) := (hCover p hp).choose_spec
  let Tg (c : Bool) (x : X) : ThreeForm :=
    if hx : x ∈ regularPlane then
      Tcalc.form (read A (σ c) (pick (σ c x) (inSphere c hx)))
        (read B (σ c) (pick (σ c x) (inSphere c hx))) x
    else 0
  let fA (p : S) : ℂ :=
    if hp : p ∈ regularSphere then normalized (read A (σ false) (pick p hp)) (ρ false p) else 0
  let fB (p : S) : ℂ :=
    if hp : p ∈ regularSphere then normalized (read B (σ false) (pick p hp)) (ρ false p) else 0
  have hGlue (c : Bool) (i : ι) :
      EqOn (Tg c) (Tcalc.form (read A (σ c) i) (read B (σ c) i)) (window U c i) := by
    intro x hx
    have hplane := inPlane hx
    let j := pick (σ c x) (inSphere c hplane)
    have hj : x ∈ window U c j := ⟨hPick (σ c x) (inSphere c hplane),hx.2⟩
    simp only [Tg, dite_eq_left hplane]
    exact (sameLabelOverlap Tcalc hOpen hReadA hReadB c i j x hx hj).1
  have hNormalize (i : ι) (p : S) (hp : p ∈ U i ∩ regularSphere) :
      fA p = normalized (read A (σ false) i) (ρ false p) ∧
      fB p = normalized (read B (σ false) i) (ρ false p) := by
    let j := pick p hp.2
    have he := (actualGeometry.readPoint false p hp.2).2.2.1
    have hi : ρ false p ∈ window U false i := by
      change σ false (ρ false p) ∈ U i ∩ regularSphere
      rwa [he]
    have hj : ρ false p ∈ window U false j := by
      change σ false (ρ false p) ∈ U j ∩ regularSphere
      rw [he]
      exact ⟨hPick p hp.2,hp.2⟩
    have hSame := sameLabelOverlap Tcalc hOpen hReadA hReadB false i j (ρ false p) hi hj
    constructor
    · simp only [fA,dite_eq_left hp.2,normalized]
      exact congrArg (fun z : ℂ => (weight (ρ false p))⁻¹ • z) hSame.2.1
    · simp only [fB,dite_eq_left hp.2,normalized]
      exact congrArg (fun z : ℂ => (weight (ρ false p))⁻¹ • z) hSame.2.2
  have hFalse (i : ι) (x : X) (hx : x ∈ window U false i) :
      wedgeDensity (read A (σ false) i) x = weight x • fA (σ false x) ∧
      wedgeDensity (read B (σ false) i) x = weight x • fB (σ false x) := by
    have he := hNormalize i (σ false x) hx
    constructor
    · rw [he.1, rightStereo, weight_normalized]
    · rw [he.2, rightStereo, weight_normalized]
  have hDensity (c : Bool) (i : ι) (x : X) (hx : x ∈ window U c i) :
      wedgeDensity (read A (σ c) i) x = weight x • fA (σ c x) ∧
      wedgeDensity (read B (σ c) i) x = weight x • fB (σ c x) := by
    cases c
    · exact hFalse i x hx
    · let p := σ true x
      let y := ρ false p
      have hY := actualGeometry.readPoint false p hx.2
      have hy : y ∈ window U false i := by
        change σ false y ∈ U i ∩ regularSphere
        rw [hY.2.2.1]
        exact hx
      have hTransition := actualGeometry.transitionPoint y hY.2.1
      have hPoint : σ false y = σ true x := hY.2.2.1
      have hJ : J y = x := calc
        J y = ρ true (σ true (J y)) := (rightStereo true _).symm
        _ = ρ true (σ true x) := congrArg (ρ true) (hTransition.1.symm.trans hPoint)
        _ = x := rightStereo true x
      have hChange := actualStereoChange Tcalc hOpen hReadA hReadB i y hy
      have hOld := hFalse i y hy
      have hDet : (fderiv ℝ J y).det ≠ 0 := ne_of_gt hTransition.2.1
      have hWeight : weight y = (fderiv ℝ J y).det * weight x := by
        rw [← hJ]
        exact hTransition.2.2.2
      have cancelDet (a' b' f : ℂ) (h₁ : a' = (fderiv ℝ J y).det • b')
          (h₂ : a' = weight y • f) : b' = weight x • f := calc
        b' = ((fderiv ℝ J y).det)⁻¹ • a' := by rw [h₁, smul_smul, inv_mul_cancel₀ hDet, one_smul]
        _ = _ := by rw [h₂, smul_smul, hWeight, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
      rw [hJ] at hChange
      rw [hPoint] at hOld
      exact ⟨cancelDet _ _ _ hChange.2.1 hOld.1, cancelDet _ _ _ hChange.2.2 hOld.2⟩
  have hLocalSigned (c : Bool) (i : ι) :=
    Tcalc.signed (window U c i) (read A (σ c) i) (read B (σ c) i)
      (windowOpen hOpen c i) (readOnWindow hOpen hReadA hReadB c i)
  have hSignedGerm (c : Bool) (i : ι) (x : X) (hx : x ∈ window U c i) (l : Fin 4) :
      (fun y => signedForm (Tg c y) l) =ᶠ[𝓝 x]
        (fun y => signedForm (Tcalc.form (read A (σ c) i) (read B (σ c) i) y) l) := by
    filter_upwards [(hGlue c i).eventuallyEq_of_mem ((windowOpen hOpen c i).mem_nhds hx)] with y hy
    exact congrArg (fun t : ThreeForm => signedForm t l) hy
  have hSmoothA : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fA regularSphere :=
    smoothFromFalseChart hOpen hCover (fun i l => (readOnWindow hOpen hReadA hReadB false i l).1)
      (fun i p hp => (hNormalize i p hp).1)
  have hSmoothB : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fB regularSphere :=
    smoothFromFalseChart hOpen hCover (fun i l => (readOnWindow hOpen hReadA hReadB false i l).2)
      (fun i p hp => (hNormalize i p hp).2)
  refine ⟨Tg, fA, fB, ?_, ?_, ?_, hSmoothA, hSmoothB, ?_, ?_, ?_, ?_⟩
  · intro c x hx
    exact dite_eq_right hx
  · intro p hp
    exact ⟨dite_eq_right hp,dite_eq_right hp⟩
  · intro c l x hx
    obtain ⟨i, hi⟩ := hCover (σ c x) (inSphere c hx)
    have hxW : x ∈ window U c i := ⟨hi,inSphere c hx⟩
    exact (((hLocalSigned c i).1 l).contDiffAt ((windowOpen hOpen c i).mem_nhds hxW)
      |>.congr_of_eventuallyEq (hSignedGerm c i x hxW l)).contDiffWithinAt
  · intro x hx v
    obtain ⟨i, hi⟩ := hCover (σ false x) (inSphere false hx)
    have hxW : x ∈ window U false i := ⟨hi,inSphere false hx⟩
    have hPoint := (actualGeometry.transitionPoint x hx).1
    have hJ : J x ∈ window U true i := by
      change σ true (J x) ∈ U i ∩ regularSphere
      rwa [← hPoint]
    have he := actualStereoChange Tcalc hOpen hReadA hReadB i x hxW
    change Tg false x v = Tg true (J x) (fun j => fderiv ℝ J x (v j))
    simp only [hGlue false i hxW, hGlue true i hJ, he.1,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  · intro c x hx
    obtain ⟨i, hi⟩ := hCover (σ c x) (inSphere c hx)
    have hxW : x ∈ window U c i := ⟨hi,inSphere c hx⟩
    have hd := (hLocalSigned c i).2 x hxW
    have hh := hDensity c i x hxW
    change (∑ l : Fin 4, dir l (fun y => signedForm (Tg c y) l) x) =
      weight x • (fA (σ c x) - fB (σ c x))
    calc
      _ = ∑ l : Fin 4, dir l (fun y => signedForm (Tcalc.form (read A (σ c) i) (read B (σ c) i) y) l) x :=
        Finset.sum_congr rfl (fun l _ => congrArg (fun L : X →L[ℝ] ℂ => L (b l))
          (hSignedGerm c i x hxW l).fderiv_eq)
      _ = wedgeDensity (read A (σ c) i) x - wedgeDensity (read B (σ c) i) x := hd
      _ = _ := by rw [hh.1, hh.2, smul_sub]
  · intro c i x hx hi
    have hxW : x ∈ window U c i := ⟨hi,inSphere c hx⟩
    refine ⟨?_, hDensity c i x hxW⟩
    intro v
    change Tg c x v = relativeValue (read A (σ c) i) (read B (σ c) i) x v
    rw [hGlue c i hxW, Tcalc.value]
  · intro D N i c hD hN hMap q x hx v
    have hLocal := actualPhysicalChange Tcalc hOpen hReadA hReadB (i := i) c hD hN hMap
    have hqx : q x ∈ window U c i := hLocal.1 hx
    have hp : N x = σ c (q x) := hLocal.2.1 hx
    have he := hLocal.2.2 x hx
    have hw := hDensity c i (q x) hqx
    have hA : wedgeDensity (read A N i) x = ((fderiv ℝ q x).det * weight (q x)) • fA (N x) := by
      rw [he.2.1, hw.1, smul_smul, hp]
    have hB : wedgeDensity (read B N i) x = ((fderiv ℝ q x).det * weight (q x)) • fB (N x) := by
      rw [he.2.2, hw.2, smul_smul, hp]
    refine ⟨?_, hA, hB⟩
    change relativeValue (read A N i) (read B N i) x v =
      Tg c (q x) (fun l => fderiv ℝ q x (v l))
    rw [← Tcalc.value, he.1, ← hGlue c i hqx, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg (Tg c (q x)) (funext fun l => rfl)


run_cmd recordBoundary "EXACT_REGULAR_SPHERE_GLUE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRelativeTransgressionGluedOnTheRegularSphere
