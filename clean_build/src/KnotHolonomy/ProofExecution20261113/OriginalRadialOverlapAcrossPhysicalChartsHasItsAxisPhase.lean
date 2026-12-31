import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
import KnotHolonomy.ProofExecution20261113.OriginalRadialGaugeTransitionPullsBackItsAxisPhase

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapAcrossPhysicalChartsHasItsAxisPhase

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B870:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B865_B863_PARENTS"

private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K

private def basis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def radial (x : E4) : E4 := !₂[0,0,x 2,x 3]

private def readForm (A : OneForm) (x : E4) : E4 →ₗ[ℝ] K where
  toFun v := ∑ i : Fin 4, v i • A i x
  map_add' u v := by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

private theorem coordinates (v : E4) : ∑ i : Fin 4, v i • basis i = v := by
  simpa only [basis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem read_basis (A : OneForm) (x : E4) (i : Fin 4) :
    readForm A x (basis i) = A i x := by
  change (∑ j : Fin 4, (basis i) j • A j x) = A i x
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ hj
    simp [basis,hj]
  · simp

private theorem read_radial (A : OneForm) (x : E4) :
    readForm A x (radial x) = x 2 • A 2 x + x 3 • A 3 x := by
  change (∑ i : Fin 4, (radial x) i • A i x) = _
  have h0 : radial x 0 = 0 := rfl
  have h1 : radial x 1 = 0 := rfl
  have h2 : radial x 2 = x 2 := rfl
  have h3 : radial x 3 = x 3 := rfl
  simp only [Fin.sum_univ_four,h0,h1,h2,h3,zero_smul,zero_add]

private theorem read_pullback (A : OneForm) (x v : E4) (L : E4 →L[ℝ] E4) :
    (∑ i : Fin 4, v i • readForm A x (L (basis i))) = readForm A x (L v) := by
  let T : E4 →ₗ[ℝ] K := (readForm A x).comp L.toLinearMap
  change (∑ i : Fin 4, v i • T (basis i)) = T v
  calc
    _ = T (∑ i : Fin 4, v i • basis i) := by simp only [map_sum,map_smul]
    _ = T v := congrArg T (coordinates v)

private theorem smooth_pullback {O₀ O₁ : Set E4} (hOpen : IsOpen O₀)
    {Φ : E4 → E4} (hSmooth : ContDiffOn ℝ ∞ Φ O₀) (hMap : MapsTo Φ O₀ O₁)
    {A : OneForm} (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O₁) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => readForm A (Φ x) (fderiv ℝ Φ x (basis i))) O₀ := by
  let u : E4 → E4 := fun x => fderiv ℝ Φ x (basis i)
  have hu : ContDiffOn ℝ ∞ u O₀ :=
    (hSmooth.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  change ContDiffOn ℝ ∞ (fun x => ∑ j : Fin 4, u x j • A j (Φ x)) O₀
  apply ContDiffOn.sum
  intro j _
  have hj : ContDiffOn ℝ ∞ (fun x => u x j) O₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hu
  exact hj.smul ((hA j).comp hSmooth hMap)

run_cmd recordBoundary "ACTUAL_COORDINATE_PULLBACK_AND_SMOOTHNESS"

theorem the_original_radial_overlap_across_physical_charts_has_its_axis_phase :
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let rotate := RoundS4CyclicGeometry.normalRotate (2 * Real.pi / (ν : ℝ));
  ∀ (O₀ O₁ : Set E4), IsOpen O₀ → IsOpen O₁ →
    (∀ x ∈ O₀, ∀ t ∈ time, scale t x ∈ O₀) →
    ∀ Φ : E4 → E4, ContDiffOn ℝ ∞ Φ O₀ → MapsTo Φ O₀ O₁ →
      (∀ x ∈ O₀, fderiv ℝ Φ x (radial x) = radial (Φ x)) →
      ∀ (A₀ A₁ : OneForm) (gauge : E4 → K),
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (A₁ i) O₁) →
        (∀ x ∈ O₀, read A₀ x (radial x) = 0) →
        (∀ y ∈ O₁, read A₁ y (radial y) = 0) →
        ContDiffOn ℝ ∞ gauge O₀ → (∀ x ∈ O₀, gauge x ∈ G) →
        (∀ x ∈ O₀, ∀ v : E4,
          read A₁ (Φ x) (fderiv ℝ Φ x v) =
            (gauge x).conjTranspose * read A₀ x v * gauge x +
              (gauge x).conjTranspose * fderiv ℝ gauge x v) →
        (∀ x ∈ O₀, gauge (rotate x) * τ = τ * gauge x) →
        let P : OneForm := fun i x => read A₁ (Φ x) (fderiv ℝ Φ x (b i));
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (P i) O₀) ∧
        (∀ x ∈ O₀, ∀ v : E4, read P x v = read A₁ (Φ x) (fderiv ℝ Φ x v)) ∧
        let W := emb ⁻¹' O₀;
        let phase := fun (i : Fin 2) (y : E2) => gauge (emb y) i i;
        IsOpen W ∧ (∀ i : Fin 2, ContDiffOn ℝ ∞ (phase i) W) ∧
        ∀ x ∈ O₀, base x ∈ W ∧
          (∀ t ∈ time, gauge (scale t x) = gauge x) ∧
          gauge x = gauge (emb (base x)) ∧
          gauge x = Matrix.diagonal (fun i => phase i (base x)) := by
  intro e4 e2 k group oneForm b scale base emb radial0 read time
    ν ell hPos hLt ζ τ rotate O₀ O₁ hO₀ _hO₁ hScale Φ hΦ hMap hΦRadial
    A₀ A₁ gauge hA₁ hA₀Radial hA₁Radial hGaugeSmooth hGaugeValue hChange hEquiv P
  have hPSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (P i) O₀ :=
    smooth_pullback hO₀ hΦ hMap hA₁ i
  have hPRead (x v : E4) : read P x v = read A₁ (Φ x) (fderiv ℝ Φ x v) :=
    read_pullback A₁ (Φ x) v (fderiv ℝ Φ x)
  have hPZero (x : E4) (hx : x ∈ O₀) : read P x (radial x) = 0 := by
    calc
      _ = read A₁ (Φ x) (fderiv ℝ Φ x (radial x)) := hPRead x (radial x)
      _ = read A₁ (Φ x) (radial (Φ x)) := congrArg (read A₁ (Φ x)) (hΦRadial x hx)
      _ = 0 := hA₁Radial (Φ x) (hMap hx)
  have hRadial (x : E4) (hx : x ∈ O₀) :
      x 2 • A₀ 2 x + x 3 • A₀ 3 x = 0 ∧ x 2 • P 2 x + x 3 • P 3 x = 0 :=
    ⟨(read_radial A₀ x).symm.trans (hA₀Radial x hx),
      (read_radial P x).symm.trans (hPZero x hx)⟩
  have hChangeBasis (x : E4) (hx : x ∈ O₀) (i : Fin 4) :
      P i x = (gauge x).conjTranspose * A₀ i x * gauge x +
        (gauge x).conjTranspose * fderiv ℝ gauge x (basis i) := by
    have h := hChange x hx (basis i)
    change P i x = (gauge x).conjTranspose * readForm A₀ x (basis i) * gauge x +
      (gauge x).conjTranspose * fderiv ℝ gauge x (basis i) at h
    rwa [read_basis] at h
  refine ⟨hPSmooth,fun x _ v => hPRead x v,?_⟩
  exact OriginalRadialGaugeTransitionPullsBackItsAxisPhase.the_original_radial_gauge_transition_pulls_back_its_axis_phase
    ν ell hPos hLt O₀ hO₀ hScale A₀ P gauge hGaugeSmooth hGaugeValue hRadial hChangeBasis hEquiv

run_cmd recordBoundary "SAME_ACTUAL_GAUGE_AXIS_PHASE"

end KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapAcrossPhysicalChartsHasItsAxisPhase
