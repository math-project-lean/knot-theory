import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses
import KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientDescendsTheSameInvariantOneForm

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B905:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B831_B851_B893_B897_PARENTS"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4

private def planeCoord (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def sphereCoord (p : E5) : ℂ := (p 3 : ℂ) + (p 4 : ℂ) * Complex.I

private def regularPlane : Set E4 := {x | planeCoord x ≠ 0}
private def regularSphere : Set S4 := {p | sphereCoord (p : E5) ≠ 0}

private def readChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem regularPlane_open : IsOpen regularPlane := by
  have h2 : Continuous (fun x : E4 => x 2) := (PiLp.proj (𝕜 := ℝ) 2 _ 2).continuous
  have h3 : Continuous (fun x : E4 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  exact isOpen_ne_fun
    ((Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp h3).mul continuous_const))
    continuous_const

private theorem regularSphere_open : IsOpen regularSphere := by
  have h3 : Continuous (fun x : E5 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  have h4 : Continuous (fun x : E5 => x 4) := (PiLp.proj (𝕜 := ℝ) 2 _ 4).continuous
  have hz : Continuous sphereCoord :=
    (Complex.continuous_ofReal.comp h3).add ((Complex.continuous_ofReal.comp h4).mul continuous_const)
  exact isOpen_ne_fun (hz.comp continuous_subtype_val) continuous_const

private theorem sphereCoord_north : sphereCoord RoundS4CyclicGeometry.north = 0 := by
  simp [sphereCoord, RoundS4CyclicGeometry.north]

private theorem sphereCoord_south : sphereCoord (-RoundS4CyclicGeometry.north) = 0 := by
  simp [sphereCoord, RoundS4CyclicGeometry.north]

private theorem read_source (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    p ∈ (readChart c).source := by
  change sphereCoord (p : E5) ≠ 0 at hp
  cases c
  · exact (RoundS4CyclicGeometry.chartZero_source p).2 (fun h => hp (h ▸ sphereCoord_south))
  · exact (RoundS4CyclicGeometry.chartInfinity_source p).2 (fun h => hp (h ▸ sphereCoord_north))

private theorem read_left (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    S4StereographicMetric.sphereMap c (readChart c p) = p := by
  have hs := read_source c p hp
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hc.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p
      ((RoundS4CyclicGeometry.chartZero_source p).1 hs)
  · rw [← hc.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p
      ((RoundS4CyclicGeometry.chartInfinity_source p).1 hs)

private theorem read_smooth (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (readChart c) p := by
  have hs := read_source c p hp
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartZeroOPH.open_source.mem_nhds hs)
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartInfinityOPH.open_source.mem_nhds hs)

private theorem sphereMap_normal (c : Bool) (x : E4) :
    sphereCoord (S4StereographicMetric.sphereMap c x : E5) =
      (S4StereographicMetric.conformalFactor x : ℂ) * planeCoord x := by
  cases c <;>
    change ((2 * x 2 / S4StereographicMetric.denominator x : ℝ) : ℂ) +
      ((2 * x 3 / S4StereographicMetric.denominator x : ℝ) : ℂ) * Complex.I =
      ((2 / S4StereographicMetric.denominator x : ℝ) : ℂ) *
        ((x 2 : ℂ) + (x 3 : ℂ) * Complex.I)
  all_goals push_cast; ring

private theorem read_regular (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    readChart c p ∈ regularPlane := by
  intro hz
  have h := sphereMap_normal c (readChart c p)
  rw [read_left c p hp, show planeCoord (readChart c p) = 0 from hz, mul_zero] at h
  exact hp h

private abbrev J := S4StereographicTransitionPositive.transition

private theorem regular_chart_preimage (c : Bool) :
    S4StereographicMetric.sphereMap c ⁻¹' regularSphere = regularPlane := by
  ext x
  change sphereCoord (S4StereographicMetric.sphereMap c x : E5) ≠ 0 ↔ planeCoord x ≠ 0
  rw [sphereMap_normal]
  have h : (S4StereographicMetric.conformalFactor x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (S4StereographicMetric.conformalFactor_positive x).ne'
  exact mul_ne_zero_iff_left h

private theorem regular_ne_zero (x : E4) (hx : x ∈ regularPlane) : x ≠ 0 := by
  intro he
  exact hx (by simp [he,planeCoord])

private theorem stereo_overlap (x : E4) (hx : x ∈ regularPlane) :
    S4StereographicMetric.sphereMap false x = S4StereographicMetric.sphereMap true (J x) := by
  rw [← S4StereographicTransitionPositive.actual_chart_transition.1,
    ← S4StereographicTransitionPositive.actual_chart_transition.2.1]
  exact (RoundS4CyclicGeometry.chart_overlap x (regular_ne_zero x hx)).symm

private theorem stereo_maps_regular : Set.MapsTo J regularPlane regularPlane := by
  intro x hx
  have hp : S4StereographicMetric.sphereMap false x ∈ regularSphere := by
    change x ∈ S4StereographicMetric.sphereMap false ⁻¹' regularSphere
    rwa [regular_chart_preimage]
  rw [stereo_overlap x hx] at hp
  change J x ∈ S4StereographicMetric.sphereMap true ⁻¹' regularSphere at hp
  rwa [regular_chart_preimage] at hp

private theorem stereo_smooth : ContDiffOn ℝ ∞ J regularPlane := by
  have hNorm : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hReflect : ContDiff ℝ ∞ RoundS4CyclicGeometry.reflectFirst :=
    RoundS4CyclicGeometry.reflectionIsometry.toContinuousLinearEquiv.contDiff
  change ContDiffOn ℝ ∞ ((fun x : E4 => (‖x‖ ^ 2)⁻¹) • RoundS4CyclicGeometry.reflectFirst) regularPlane
  exact (hNorm.contDiffOn.inv (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (regular_ne_zero x hx)))).smul
    hReflect.contDiffOn

private theorem stereo_norm_sq (x : E4) (hx : x ≠ 0) : ‖J x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hr : ‖RoundS4CyclicGeometry.reflectFirst x‖ = ‖x‖ :=
    RoundS4CyclicGeometry.reflectionIsometry.norm_map x
  simp only [J,S4StereographicTransitionPositive.transition,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg ‖x‖),hr]
  field_simp

private theorem stereo_det (x : E4) (hx : x ≠ 0) :
    (fderiv ℝ J x).det = (‖x‖ ^ 8)⁻¹ := by
  have h := (S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.2.1
  have hm := LinearMap.det_toMatrix
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) (fderiv ℝ J x).toLinearMap
  change LinearMap.det (fderiv ℝ J x).toLinearMap = _
  rw [← hm]
  exact h

private theorem signed_density (x : E4) (hx : x ≠ 0) :
    S4StereographicMetric.conformalDensity x =
      (fderiv ℝ J x).det * S4StereographicMetric.conformalDensity (J x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hn8 : ‖x‖ ^ 8 ≠ 0 := pow_ne_zero _ hn
  change (2 / (1 + ‖x‖ ^ 2)) ^ 4 =
    (fderiv ℝ J x).det * (2 / (1 + ‖J x‖ ^ 2)) ^ 4
  rw [stereo_det x hx,stereo_norm_sq x hx]
  field_simp
  ring

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Vec (p : S4) := TangentSpace (𝓡 4) p
private abbrev TS := TangentBundle (𝓡 4) S4
private abbrev TE := TangentBundle 𝓘(ℝ,E4) E4
private abbrev basis := S4StereographicMetric.basis

private def matrixAssembly : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Mat :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private def matrixEntry (i j : Fin 2) : Mat →L[ℝ] ℂ :=
  (show Mat →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem smooth_matrix {D : Set E4} {M : E4 → Mat}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) D) : ContDiffOn ℝ ∞ M D := by
  have hEntries : ContDiffOn ℝ ∞ (fun x (i j : Fin 2) => M x i j) D :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => h i j))
  exact matrixAssembly.contDiff.comp_contDiffOn hEntries

private theorem smooth_tangent_read {D : Set E4} (hD : IsOpen D)
    (N : E4 → S4) (hN : ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D) (w : E4) :
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4).tangent ∞
      (fun x => (⟨N x,mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w⟩ : TS)) D := by
  let seed : E4 → TE := fun x => ⟨x,w⟩
  have hSeed : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4).tangent ∞ seed := by
    intro x
    change ContMDiffAt 𝓘(ℝ,E4) (𝓘(ℝ,E4).prod 𝓘(ℝ,E4)) ∞
      (fun y => (⟨y,w⟩ : TE)) x
    refine (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,E4))
      (E := TangentSpace (𝓘(ℝ,E4))) (s := fun _ : E4 => w) x).mpr ?_
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ,E4)) (x := x) (c := w))
  have ht := hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
  have hc := ht.comp hSeed.contMDiffOn (fun x hx => hx)
  refine hc.congr (fun x hx => ?_)
  change (⟨N x,mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w⟩ : TS) =
    ⟨N x,mfderivWithin 𝓘(ℝ,E4) (𝓡 4) N D x w⟩
  rw [mfderivWithin_of_mem_nhds (hD.mem_nhds hx)]

private theorem matrix_derivative_read {N : E4 → S4} {g : S4 → Mat} {x : E4}
    (hN : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x)
    (hg : ∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun p => g p i j) (N x))
    (hG : DifferentiableAt ℝ (g ∘ N) x) (w : E4) :
    fderiv ℝ (g ∘ N) x w = Matrix.of (fun i j : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun p => g p i j) (N x)
        (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w))) := by
  apply Matrix.ext
  intro i j
  let L := matrixEntry i j
  have hEntry := (L.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  have h1 : (fderiv ℝ (g ∘ N) x w) i j = fderiv ℝ ((fun p => g p i j) ∘ N) x w :=
    (DFunLike.congr_fun hEntry w).symm
  have h2 := mvfderiv_comp_apply x (hg i j) hN w
  rw [mvfderiv_eq_fderiv] at h2
  exact h1.trans h2

private theorem coordinate_expansion (w : E4) : ∑ j : Fin 4, w j • basis j = w := by
  simpa only [basis,S4StereographicMetric.basis,
    EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_DENSITY_AND_TANGENT_READS"

theorem the_original_native_connection_reads_in_its_actual_physical_charts :
let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let b := S4StereographicMetric.basis;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun p : S => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let O₄ : Set E4 := {x | z4 x ≠ 0};
let O : Set S := {p | z5 p ≠ 0};
let J := S4StereographicTransitionPositive.transition;
let σ := S4StereographicMetric.sphereMap;
let ρ : Bool → OpenPartialHomeomorph S E4 := fun c =>
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
let weight := S4StereographicMetric.conformalDensity;
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let pull := fun (q : E4 → E4) (a : Fin 4 → E4 → K) (i : Fin 4) (x : E4) =>
  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • a j (q x);
IsOpen O₄ ∧ IsOpen O ∧
(∀ c, σ c ⁻¹' O = O₄) ∧
(∀ c p, p ∈ O → p ∈ (ρ c).source ∧ ρ c p ∈ O₄ ∧ σ c (ρ c p) = p ∧
  ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (ρ c) p) ∧
(ContDiffOn ℝ ∞ J O₄ ∧ MapsTo J O₄ O₄ ∧
  ∀ x ∈ O₄, σ false x = σ true (J x) ∧
    0 < (fderiv ℝ J x).det ∧ 0 < weight x ∧
    weight x = (fderiv ℝ J x).det * weight (J x)) ∧
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K)
  (A : ι → (p : S) → Vec p →L[ℝ] K),
  let read := fun (N : E4 → S) (i : ι) (j : Fin 4) (x : E4) =>
    A i (N x) ((mfderiv 𝓘(ℝ,E4) (𝓡 4) N x) (b j));
  (∀ i, IsOpen (U i)) →
  (∀ i l m, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
    (fun t : TangentBundle (𝓡 4) S => A i t.proj t.snd l m)
    ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (U i ∩ O))) →
  (∀ i j l m, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p l m) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p * g j i p = 1 ∧ g j i p * g i j p = 1) →
  (∀ i j p, p ∈ (U i ∩ U j) ∩ O → ∀ v : Vec p,
    Matrix.of (fun l m : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q l m) p v)) =
      g i j p * A i p v - A j p v * g i j p) →
  (∀ (D : Set E4) (N : E4 → S) (i : ι), IsOpen D →
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D → MapsTo N D (U i ∩ O) →
    ∀ l, ContDiffOn ℝ ∞ (read N i l) D) ∧
  (∀ (D : Set E4) (N : E4 → S) (i j : ι), IsOpen D →
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D → MapsTo N D ((U i ∩ U j) ∩ O) →
    let G := g i j ∘ N;
    let H := g j i ∘ N;
    ContDiffOn ℝ ∞ G D ∧ ContDiffOn ℝ ∞ H D ∧
    (∀ x ∈ D, G x * H x = 1 ∧ H x * G x = 1) ∧
    ∀ x ∈ D, ∀ l, read N j l x =
      G x * read N i l x * H x - d l G x * H x) ∧
  ∀ (D V : Set E4) (N P : E4 → S) (q : E4 → E4) (i : ι), IsOpen D → IsOpen V →
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D →
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ P V →
    ContDiffOn ℝ ∞ q D → MapsTo q D V → EqOn N (P ∘ q) D →
    ∀ x ∈ D, ∀ l, read N i l x = pull q (read P i) l x := by
  intro S E4' E5' K Vec' b z4 z5 O₄ O J' σ ρ weight d pull
  refine ⟨regularPlane_open,regularSphere_open,regular_chart_preimage,?_,?_,?_⟩
  · intro c p hp
    exact ⟨read_source c p hp,read_regular c p hp,read_left c p hp,read_smooth c p hp⟩
  · refine ⟨stereo_smooth,stereo_maps_regular,?_⟩
    intro x hx
    have hn : x ≠ 0 := regular_ne_zero x hx
    refine ⟨stereo_overlap x hx,?_,?_,signed_density x hn⟩
    · change 0 < (fderiv ℝ J x).det
      rw [stereo_det x hn]
      positivity
    · exact pow_pos (S4StereographicMetric.conformalFactor_positive x) 4
  · intro ι U g A read hOpen hCoefficients hEntries hInverse hLaw
    refine ⟨?_,?_,?_⟩
    · intro D N i hD hN hMap l
      apply smooth_matrix
      intro j k
      have hLift := smooth_tangent_read hD N hN (b l)
      exact ((hCoefficients i j k).comp hLift (fun x hx => hMap hx)).contDiffOn
    · intro D N i j hD hN hMap G H
      have hG : ContDiffOn ℝ ∞ G D := by
        apply smooth_matrix
        intro l m
        exact ((hEntries i j l m).comp hN (fun x hx => (hMap hx).1)).contDiffOn
      have hH : ContDiffOn ℝ ∞ H D := by
        apply smooth_matrix
        intro l m
        exact ((hEntries j i l m).comp hN (fun x hx => ⟨(hMap hx).1.2,(hMap hx).1.1⟩)).contDiffOn
      refine ⟨hG,hH,fun x hx => hInverse i j (N x) (hMap hx).1,?_⟩
      intro x hx l
      have hNX : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x :=
        (hN.contMDiffAt (hD.mem_nhds hx)).mdifferentiableAt (by simp)
      have hEntry (r c : Fin 2) : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ)
          (fun p => g i j p r c) (N x) :=
        ((hEntries i j r c).contMDiffAt (((hOpen i).inter (hOpen j)).mem_nhds (hMap hx).1)).mdifferentiableAt (by simp)
      have hGX : DifferentiableAt ℝ G x :=
        (hG.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
      have hDiff : d l G x = G x * read N i l x - read N j l x * G x :=
        (matrix_derivative_read hNX hEntry hGX (b l)).trans
          (hLaw i j (N x) (hMap hx) (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b l)))
      have hgH : G x * H x = 1 := (hInverse i j (N x) (hMap hx).1).1
      rw [hDiff,sub_mul,mul_assoc (read N j l x),hgH,mul_one]
      abel
    · intro D V N P q i hD hV _hN hP hQ hMap hEq x hx l
      have hPAt : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) P (q x) :=
        (hP.contMDiffAt (hV.mem_nhds (hMap hx))).mdifferentiableAt (by simp)
      have hQAt : MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) q x :=
        (hQ.contMDiffOn.contMDiffAt (hD.mem_nhds hx)).mdifferentiableAt (by simp)
      have hGerm : N =ᶠ[𝓝 x] P ∘ q :=
        Filter.eventually_of_mem (hD.mem_nhds hx) hEq
      have hSameVector :
          (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b l) : E4) =
            (mfderiv 𝓘(ℝ,E4) (𝓡 4) (P ∘ q) x (b l) : E4) :=
        DFunLike.congr_fun (hGerm.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓡 4)) (b l)
      let w : E4 := fderiv ℝ q x (b l)
      have hChain := mfderiv_comp_apply x hPAt hQAt (b l)
      rw [mfderiv_eq_fderiv] at hChain
      let A0 : S → E4 →L[ℝ] K := fun p => A i p
      have hPoint : N x = P (q x) := hEq hx
      have ha : A0 (N x) = A0 (P (q x)) := congrArg A0 hPoint
      let DP : E4 →L[ℝ] E4 := mfderiv 𝓘(ℝ,E4) (𝓡 4) P (q x)
      have hVector : (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b l) : E4) = DP w :=
        hSameVector.trans hChain
      let L : E4 →L[ℝ] K := (A0 (P (q x))).comp DP
      have hValue : A0 (N x) (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b l)) =
          A0 (P (q x)) (DP w) :=
        congrArg₂ (fun (B : E4 →L[ℝ] K) (z : E4) => B z) ha hVector
      calc
        read N i l x = L w := hValue
        _ = L (∑ j : Fin 4, w j • b j) := congrArg L (coordinate_expansion w).symm
        _ = pull q (read P i) l x := by
          change L (∑ j : Fin 4, w j • b j) = ∑ j : Fin 4, w j • L (b j)
          simp only [map_sum,map_smul]

run_cmd recordBoundary "SAME_PHYSICAL_CONNECTION_AND_PULLBACK_LAWS"

end KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts
