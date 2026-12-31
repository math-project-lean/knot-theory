import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
import KnotHolonomy.ProofExecution20261113.OriginalAxisBallOverlapsAreRadiallyStableAndQuotientSaturated

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113 Filter
open scoped BigOperators Real InnerProductSpace _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTubeCoversTheFixedAxisWithItsExactRetraction

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B887:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B836_B883_PARENTS"

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4
private abbrev Axis := ↥RoundS4CyclicGeometry.axis
private abbrev W := ℝ × ℝ

private def radius (z : W) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
private def normal (z : W) : E5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5)
private def read (x : E4) : W := (x 2,x 3)
private def read5 (x : E5) : W := (x 3,x 4)
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def emb (u : E2) : E4 := !₂[u 0,u 1,0,0]
private def pairComplex (z : W) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
private def z4 (x : E4) : ℂ := pairComplex (read x)
private def z5 (x : E5) : ℂ := pairComplex (read5 x)
private def power (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n
private def powerPair (n : ℕ) (z : W) : W := ((power n (pairComplex z)).re,(power n (pairComplex z)).im)
private def Q (n : ℕ) (x : E4) : E4 := !₂[x 0,x 1,(power n (z4 x)).re,(power n (z4 x)).im]


private theorem radius_nonneg (z : W) : 0 ≤ radius z := Real.sqrt_nonneg _
private theorem radius_sq (z : W) : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)

private theorem norm_pairComplex (z : W) : ‖pairComplex z‖ = radius z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (radius_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,radius_sq]
  simp [pairComplex]
  ring

private theorem power_norm (n : ℕ) (z : ℂ) : ‖power n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz,power]
  · rw [power,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz),one_pow,mul_one]

private theorem powerPair_complex (n : ℕ) (z : W) : pairComplex (powerPair n z) = power n (pairComplex z) :=
  Complex.re_add_im _

private theorem powerPair_radius (n : ℕ) (z : W) : radius (powerPair n z) = radius z := by
  rw [← norm_pairComplex, powerPair_complex, power_norm,norm_pairComplex]

private theorem eq5_of_coordinates {x y : E5} (h0 : x 0 = y 0)
    (h1 : x 1 = y 1) (h2 : x 2 = y 2) (hz : z5 x = z5 y) : x = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · simpa [z5,read5,pairComplex] using congrArg Complex.re hz
  · simpa [z5,read5,pairComplex] using congrArg Complex.im hz

private theorem sinc_positive {r : ℝ} (hr : 0 ≤ r) (hπ : r < Real.pi / 2) : 0 < Real.sinc r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · rw [Real.sinc_of_ne_zero hr0]
    have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])) hp

private abbrev K := Matrix (Fin 2) (Fin 2) ℂ

private theorem generator_mem (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν) :
    let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
    Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro ζ
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell]
  let unit : ℂ → ℂ := fun z => z / (‖z‖ : ℂ)
  let Kill : ℂ → K := fun z =>
    if z = 0 then 1 else Matrix.diagonal ![unit z ^ (-(ell : ℤ)),unit z ^ ell]
  obtain ⟨_,_,_,_,_,_,hKill,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hPos hLt Unit
  have hOne : Kill 1 = 1 := by
    have hEntries : (![1,1] : Fin 2 → ℂ) = fun _ => 1 := by
      funext i
      fin_cases i <;> rfl
    simp only [Kill,one_ne_zero,ite_false,unit,norm_one,Complex.ofReal_one,div_one,one_zpow,
      one_pow,hEntries,Matrix.diagonal_one]
  have hK : Kill (ζ * 1) = τ * Kill 1 := (hKill 1).2 one_ne_zero
  rw [hOne,mul_one,mul_one] at hK
  change τ ∈ _
  rw [← hK]
  exact (hKill ζ).1

private theorem base_emb (u : E2) : base (emb u) = u := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem read_emb (u : E2) : read (emb u) = (0,0) := rfl

private theorem radius_zero : radius (0,0) = 0 := by simp [radius]

private theorem axis_read_zero (p : S4) (hp : p ∈ RoundS4CyclicGeometry.axis) :
    read5 (p : E5) = (0,0) := Prod.ext hp.1 hp.2

private theorem axis_complex_zero (p : S4) (hp : p ∈ RoundS4CyclicGeometry.axis) :
    z5 (p : E5) = 0 := by
  rw [z5,axis_read_zero p hp]
  simp [pairComplex]

private theorem quotient_fixes_axis (ν : ℕ) (q : ContinuousMap S4 S4)
    (hRead : ∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5)))
    (p : S4) (hp : p ∈ RoundS4CyclicGeometry.axis) : q p = p := by
  obtain ⟨h0,h1,h2,hz⟩ := hRead p
  apply Subtype.ext (eq5_of_coordinates h0 h1 h2 ?_)
  rw [hz,axis_complex_zero p hp]
  simp [power]

private abbrev TubeFormula (F : Axis × W → S4) :=
  ∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z

private theorem tube_center (F : Axis × W → S4) (hF : TubeFormula F) (y : Axis) :
    F (y,(0,0)) = (y : S4) := by
  apply Subtype.ext
  rw [hF y (0,0),radius_zero]
  simp [normal]

private theorem tube_complex_normal (F : Axis × W → S4) (hF : TubeFormula F)
    (y : Axis) (z : W) :
    z5 (F (y,z) : E5) = (Real.sinc (radius z) : ℂ) * pairComplex z := by
  rw [hF y z]
  have h3 : ((y : S4) : E5) 3 = 0 := y.property.1
  have h4 : ((y : S4) : E5) 4 = 0 := y.property.2
  norm_num [z5,read5,pairComplex,normal,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul,h3,h4]
  ring

private theorem tube_axis_coordinates (F : Axis × W → S4) (hF : TubeFormula F)
    (y : Axis) (x : E4) (hR : radius (read x) < Real.pi / 2)
    (hAxis : F (y,read x) ∈ RoundS4CyclicGeometry.axis) : x = emb (base x) := by
  have hPos := sinc_positive (radius_nonneg (read x)) hR
  have hSinc : (Real.sinc (radius (read x)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos.ne'
  have hMul := (tube_complex_normal F hF y (read x)).symm.trans (axis_complex_zero _ hAxis)
  have hZero := (mul_eq_zero.mp hMul).resolve_left hSinc
  have h2 : x 2 = 0 := by
    simpa [pairComplex,read] using congrArg Complex.re hZero
  have h3 : x 3 = 0 := by
    simpa [pairComplex,read] using congrArg Complex.im hZero
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h2
  · exact h3

private theorem quotient_radius (ν : ℕ) (x : E4) :
    radius (read (Q ν x)) = radius (read x) :=
  powerPair_radius ν (read x)

run_cmd recordBoundary "ACTUAL_GENERATOR_AND_NATIVE_NORMAL_COORDINATES"

theorem the_original_tube_covers_the_fixed_axis_with_its_exact_retraction :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normalRead := fun (p : S) => ((p : E5) 3, (p : E5) 4);
let basePart := fun (p : S) => (p : E5) - normal (normalRead p);
let T : Set S := {p | basePart p ≠ 0};
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let power := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Q := fun (ν : ℕ) (x : E4) =>
  (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let readNormal := fun x : E4 => (x 2,x 3);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  τ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ (axisProj : Tube → S) (F : Axis × W → S) (axisChart : Bool → E2 → Axis),
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5))) ∧
      (∀ y : S, y ∈ RoundS4CyclicGeometry.axis → q y = y) ∧
      (∀ x y : S, q x = q y ↔ ∃ k : ℕ, k < ν ∧
        y = RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * (2 * Real.pi / (ν : ℝ))) x) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
      (∀ p : Tube, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
        (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
      (∀ (y : Axis) (z : W), (F (y,z) : E5) = Real.cos (radius z) • ((y : S) : E5) +
        Real.sinc (radius z) • normal z) ∧
      (∀ (c : Bool) (u : E2), (axisChart c u : S) = S4StereographicMetric.sphereMap c (emb u)) ∧
      let G := fun (c : Bool) (x : E4) => F (axisChart c (base x),readNormal x);
      (∀ c : Bool, ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ (G c)) ∧
      (∀ (c : Bool) (x : E4), radius (readNormal x) < Real.pi / 2 →
        q (G c x) = G c (Q ν x) ∧
        ∀ θ : ℝ, RoundS4CyclicGeometry.sphereRotate θ (G c x) =
          G c (RoundS4CyclicGeometry.normalRotate θ x)) ∧
      ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
        let D : Set E4 := {x | radius (readNormal x) < ε};
        let V : Set S := {p | radius (normalRead p) < Real.sin ε};
        IsOpen D ∧ V = G false '' D ∪ G true '' D ∧
        (∀ y : S, y ∈ RoundS4CyclicGeometry.axis → ∃ (c : Bool) (u : E2),
          emb u ∈ D ∧ G c (emb u) = y) ∧
        (∀ (c : Bool) (u : E2), G c (emb u) ∈ RoundS4CyclicGeometry.axis) ∧
        (∀ x ∈ D, Q ν x ∈ D) ∧
        ∃ R : Bool → S → E4,
          (∀ c : Bool,
            IsOpen (G c '' D) ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (R c) (G c '' D) ∧
            (∀ x ∈ D, R c (G c x) = x ∧ ∃ hx : G c x ∈ T,
              axisProj ⟨G c x,hx⟩ = (axisChart c (base x) : S) ∧
              axisProj ⟨G c x,hx⟩ = G c (emb (base x))) ∧
            (∀ p ∈ G c '' D, R c p ∈ D ∧ G c (R c p) = p) ∧
            (∀ x ∈ D, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
              scale t x ∈ D ∧
              G c (scale t x) = F (axisChart c (base x),t • readNormal x))) ∧
          (∀ (c d : Bool),
            let O : Set E4 := D ∩ (G c ⁻¹' (G d '' D));
            let Φ := fun x : E4 => R d (G c x);
            IsOpen O ∧ ContDiffOn ℝ ∞ Φ O ∧
            (∀ x ∈ O, Φ x ∈ D ∧ G d (Φ x) = G c x ∧
              axisChart d (base (Φ x)) = axisChart c (base x) ∧
              readNormal (Φ x) = readNormal x ∧
              fderiv ℝ Φ x (radial x) = radial (Φ x) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ O ∧
                Φ (scale t x) = scale t (Φ x)) ∧
            ∀ x ∈ D, q (G c x) ∈ G d '' D ↔ G c x ∈ G d '' D) ∧
          ∀ (c d : Bool) (W₀ W₁ : Set E4),
            IsOpen W₀ → IsOpen W₁ → W₀ ⊆ D → W₁ ⊆ D →
            (∀ x ∈ W₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W₀) →
            (∀ x ∈ W₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W₁) →
            let rotate := RoundS4CyclicGeometry.normalRotate (2 * Real.pi / (ν : ℝ));
            MapsTo rotate W₀ W₀ → MapsTo rotate W₁ W₁ →
            let U₀ := G c '' W₀;
            let U₁ := G d '' W₁;
            let O := W₀ ∩ G c ⁻¹' U₁;
            let Φ := fun x : E4 => R d (G c x);
            IsOpen U₀ ∧ IsOpen U₁ ∧
            (∀ p ∈ U₀, ∀ p' : S, q p = q p' → p' ∈ U₀) ∧
            (∀ p ∈ U₁, ∀ p' : S, q p = q p' → p' ∈ U₁) ∧
            G c '' O = U₀ ∩ U₁ ∧ q '' (G c '' O) = (q '' U₀) ∩ (q '' U₁) ∧
            IsOpen O ∧ ContDiffOn ℝ ∞ Φ O ∧ MapsTo Φ O W₁ ∧ MapsTo rotate O O ∧
            (∀ x ∈ O, Φ (rotate x) = rotate (Φ x)) ∧
            ∀ x ∈ O, G d (Φ x) = G c x ∧ fderiv ℝ Φ x (radial x) = radial (Φ x) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ O ∧ Φ (scale t x) = scale t (Φ x) := by
  intro e2 e4 e5 S Axis' W' rad normV normalRead basePart T z4' z5' power' Q'
    emb' base' scale' readNormal radial ν ell hPos hLt K' ζ τ
  obtain ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,hFibre,hAxisSmooth,hAxisRead,
    hF,hAxis,hGsm,hGq,hTube⟩ :=
    OriginalAxisBallOverlapsAreRadiallyStableAndQuotientSaturated.the_original_axis_ball_overlaps_are_radially_stable_and_quotient_saturated
      ν ell hPos hLt
  refine ⟨generator_mem ν ell hPos hLt,q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,
    quotient_fixes_axis ν q hqRead,hFibre,hAxisSmooth,hAxisRead,hF,hAxis,?_⟩
  intro G
  refine ⟨hGsm,hGq,?_⟩
  have hCenter (c : Bool) (u : E2) : G c (emb u) = (axisChart c u : S) := by
    change F (axisChart c (base (emb u)),read (emb u)) = (axisChart c u : S)
    rw [base_emb,read_emb]
    exact tube_center F hF (axisChart c u)
  intro ε hε hπ D V
  obtain ⟨hD,hV,R,hR,hLarge,hSmall⟩ := hTube ε hε hπ
  have hEmb (u : E2) : emb u ∈ D := by
    change radius (read (emb u)) < ε
    rw [read_emb,radius_zero]
    exact hε
  have hCoverAxis (y : S) (hy : y ∈ RoundS4CyclicGeometry.axis) :
      ∃ (c : Bool) (u : E2), emb u ∈ D ∧ G c (emb u) = y := by
    have hSin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
    have hyV : y ∈ V := by
      change radius (read5 (y : E5)) < Real.sin ε
      rw [axis_read_zero y hy,radius_zero]
      exact hSin
    have hChart (c : Bool) (x : E4) (hx : x ∈ D) (heq : G c x = y) :
        ∃ (c : Bool) (u : E2), emb u ∈ D ∧ G c (emb u) = y := by
      have hFAxis : F (axisChart c (base x),read x) ∈ RoundS4CyclicGeometry.axis := by
        change G c x ∈ RoundS4CyclicGeometry.axis
        rw [heq]
        exact hy
      have hxR : radius (read x) < Real.pi / 2 :=
        (show radius (read x) < ε from hx).trans hπ
      have hAxisX := tube_axis_coordinates F hF (axisChart c (base x)) x hxR hFAxis
      exact ⟨c,base x,hEmb (base x),(congrArg (G c) hAxisX).symm.trans heq⟩
    have hVCover : V = G false '' D ∪ G true '' D := hV
    have hyCover : y ∈ G false '' D ∪ G true '' D := hVCover ▸ hyV
    rcases hyCover with ⟨x,hx,heq⟩ | ⟨x,hx,heq⟩
    · exact hChart false x hx heq
    · exact hChart true x hx heq
  have hEmbAxis (c : Bool) (u : E2) :
      G c (emb u) ∈ RoundS4CyclicGeometry.axis := by
    rw [hCenter]
    exact (axisChart c u).property
  have hQD (x : E4) (hx : x ∈ D) : Q' ν x ∈ D := by
    change radius (read (Q ν x)) < ε
    rw [quotient_radius]
    exact hx
  refine ⟨hD,hV,hCoverAxis,hEmbAxis,hQD,R,?_,hLarge,hSmall⟩
  intro c
  refine ⟨(hR c).1,(hR c).2.1,?_,(hR c).2.2.2.1,(hR c).2.2.2.2⟩
  intro x hx
  obtain ⟨hLeft,hTx,hProj⟩ := (hR c).2.2.1 x hx
  exact ⟨hLeft,hTx,hProj,hProj.trans (hCenter c (base x)).symm⟩

run_cmd recordBoundary "SAME_AXIS_COVER_AND_EXACT_RETRACTION"

end KnotHolonomy.ProofExecution20261113.OriginalTubeCoversTheFixedAxisWithItsExactRetraction
