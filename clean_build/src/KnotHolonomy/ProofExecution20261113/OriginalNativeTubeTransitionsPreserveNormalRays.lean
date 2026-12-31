import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113 Filter
open scoped BigOperators Real InnerProductSpace _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B865:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B855_B850_PARENTS"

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
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def emb (u : E2) : E4 := !₂[u 0,u 1,0,0]
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0,x 1,t * x 2,t * x 3]
private def pairComplex (z : W) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
private def z4 (x : E4) : ℂ := pairComplex (read x)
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


private def radial (x : E4) : E4 := !₂[0,0,x 2,x 3]

private def withNormal (x : E4) (z : W) : E4 := !₂[x 0,x 1,z.1,z.2]

private theorem scale_eq (t : ℝ) (x : E4) : scale t x = emb (base x) + t • radial x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> norm_num [scale,emb,base,radial,PiLp.smul_apply,smul_eq_mul]

private theorem scale_one (x : E4) : scale 1 x = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [scale]

private theorem scale_derivative (x : E4) (t : ℝ) :
    HasDerivAt (fun s => scale s x) (radial x) t := by
  have h := ((hasDerivAt_id' t).smul_const (radial x)).const_add (emb (base x))
  simpa only [scale_eq,one_smul] using h

private theorem quotient_radius (ν : ℕ) (x : E4) :
    radius (read (Q ν x)) = radius (read x) :=
  powerPair_radius ν (read x)

run_cmd recordBoundary "LITERAL_RADIAL_DERIVATIVE_AND_QUOTIENT_RADIUS"

private theorem tube_injective (F : Axis × W → S4)
    (hF : ∀ (y : Axis) (z : W), (F (y,z) : E5) =
      Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    Set.InjOn F {a : Axis × W | radius a.2 < ε} := by
  obtain ⟨_,_,_,_,_,_,hTube⟩ :=
    OriginalFixedAxisTubeHasItsSmoothRetraction.the_original_fixed_axis_tube_has_its_smooth_retraction
  obtain ⟨_,e,hForward,_,_⟩ := hTube ε hε hπ
  have hRead (a : {a : Axis × W | radius a.2 < ε}) : (e a : S4) = F a.1 := by
    apply Subtype.ext
    exact (hForward a).trans (hF a.1.1 a.1.2).symm
  intro x hx y hy hh
  let xa : {a : Axis × W | radius a.2 < ε} := ⟨x,hx⟩
  let ya : {a : Axis × W | radius a.2 < ε} := ⟨y,hy⟩
  have h : e xa = e ya := Subtype.ext ((hRead xa).trans (hh.trans (hRead ya).symm))
  exact congrArg Subtype.val (e.injective h)

run_cmd recordBoundary "SAME_ACTUAL_TUBE_INJECTIVITY"

theorem the_original_native_tube_transitions_preserve_normal_rays :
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
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ (axisProj : Tube → S) (F : Axis × W → S) (axisChart : Bool → E2 → Axis),
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5))) ∧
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
        ∃ R : Bool → S → E4,
          (∀ c : Bool,
            IsOpen (G c '' D) ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (R c) (G c '' D) ∧
            (∀ x ∈ D, R c (G c x) = x ∧ ∃ hx : G c x ∈ T,
              axisProj ⟨G c x,hx⟩ = (axisChart c (base x) : S)) ∧
            (∀ p ∈ G c '' D, R c p ∈ D ∧ G c (R c p) = p) ∧
            (∀ x ∈ D, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
              scale t x ∈ D ∧
              G c (scale t x) = F (axisChart c (base x),t • readNormal x))) ∧
          ∀ (c d : Bool),
            let O : Set E4 := D ∩ (G c ⁻¹' (G d '' D));
            let Φ := fun x : E4 => R d (G c x);
            IsOpen O ∧ ContDiffOn ℝ ∞ Φ O ∧
            (∀ x ∈ O, Φ x ∈ D ∧ G d (Φ x) = G c x ∧
              axisChart d (base (Φ x)) = axisChart c (base x) ∧
              readNormal (Φ x) = readNormal x ∧
              fderiv ℝ Φ x (radial x) = radial (Φ x) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ O ∧
                Φ (scale t x) = scale t (Φ x)) ∧
            ∀ x ∈ D, q (G c x) ∈ G d '' D ↔ G c x ∈ G d '' D := by
  intro e2 e4 e5 s axis w r n nr bp tubeSet z4 z5 power0 quotient0
    embed0 base0 scale0 read0 radial0 ν ell hPos hLt
  obtain ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,hAxisSmooth,hAxisRead,
    hF,hAxis,hGsm,hGq,hTube⟩ :=
    OriginalFixedAxisHasItsEquivariantNativeTubeCharts.the_original_fixed_axis_has_its_equivariant_native_tube_charts
      ν ell hPos hLt
  refine ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,hAxisSmooth,hAxisRead,hF,hAxis,?_⟩
  intro G
  refine ⟨hGsm,hGq,?_⟩
  intro ε hε hπ D V
  obtain ⟨hD,hV,R,hR⟩ := hTube ε hε hπ
  refine ⟨hD,hV,R,hR,?_⟩
  intro c d O Φ
  have hO : IsOpen O := hD.inter ((hR d).1.preimage (hGsm c).continuous)
  have hΦ : ContDiffOn ℝ ∞ Φ O := by
    apply ContMDiffOn.contDiffOn
    exact (hR d).2.1.comp (hGsm c).contMDiffOn (fun _ hx => hx.2)
  have hFInj := tube_injective F hF ε hε hπ
  refine ⟨hO,hΦ,?_,?_⟩
  · intro x hx
    let y : E4 := Φ x
    have hY : y ∈ D ∧ G d y = G c x := (hR d).2.2.2.1 _ hx.2
    have hCoords : (axisChart d (base y),read y) = (axisChart c (base x),read x) :=
      hFInj hY.1 hx.1 hY.2
    have hAxisEqual : axisChart d (base y) = axisChart c (base x) :=
      congrArg Prod.fst hCoords
    have hReadEqual : read y = read x := congrArg Prod.snd hCoords
    have hScaleEq (t : ℝ) : G d (scale t y) = G c (scale t x) := by
      change F (axisChart d (base y),t • read y) = F (axisChart c (base x),t • read x)
      rw [hAxisEqual,hReadEqual]
    have hScale (t : ℝ) (htx : scale t x ∈ D) (hty : scale t y ∈ D) :
        scale t x ∈ O ∧ Φ (scale t x) = scale t y := by
      refine ⟨⟨htx,⟨scale t y,hty,hScaleEq t⟩⟩,?_⟩
      exact (congrArg (R d) (hScaleEq t)).symm.trans ((hR d).2.2.1 _ hty).1
    refine ⟨hY.1,hY.2,hAxisEqual,hReadEqual,?_,?_⟩
    · have hAtD (v : E4) (hv : v ∈ D) :
          ∀ᶠ t in 𝓝 (1 : ℝ), scale t v ∈ D :=
        (scale_derivative v 1).continuousAt.eventually
          (hD.eventually_mem (show scale 1 v ∈ D by rwa [scale_one]))
      have hEv :
          (fun t => scale t y) =ᶠ[𝓝 (1 : ℝ)] (Φ ∘ fun t => scale t x) := by
        filter_upwards [hAtD x hx.1,hAtD y hY.1] with t htx hty
        exact (hScale t htx hty).2.symm
      have hf : HasFDerivAt Φ (fderiv ℝ Φ x) (scale 1 x) := by
        rw [scale_one]
        exact ((hΦ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hComp : HasDerivAt (Φ ∘ fun t => scale t x)
          (fderiv ℝ Φ x (radial x)) 1 :=
        hf.comp_hasDerivAt (1 : ℝ) (scale_derivative x 1)
      exact (hComp.congr_of_eventuallyEq hEv).unique (scale_derivative y 1)
    · intro t ht
      exact hScale t ((hR c).2.2.2.2 _ hx.1 t ht).1
        ((hR d).2.2.2.2 _ hY.1 t ht).1
  · have hQat {x : E4} (hx : x ∈ D) : Q ν x ∈ D := by
      change radius (read (Q ν x)) < ε
      rwa [quotient_radius]
    have hComm (b : Bool) (v : E4) (hv : v ∈ D) : q (G b v) = G b (Q ν v) :=
      (hGq b v ((show radius (read v) < ε from hv).trans hπ)).1
    intro x hx
    constructor
    · rintro ⟨y,hy,hEq⟩
      have hCoords : (axisChart d (base y),read y) =
          (axisChart c (base (Q ν x)),read (Q ν x)) :=
        hFInj hy (hQat hx) (hEq.trans (hComm c x hx))
      have hAxisEqual : axisChart d (base y) = axisChart c (base x) :=
        congrArg Prod.fst hCoords
      refine ⟨withNormal y (read x),hx,?_⟩
      change F (axisChart d (base y),read x) = F (axisChart c (base x),read x)
      rw [hAxisEqual]
    · rintro ⟨y,hy,hEq⟩
      exact ⟨Q ν y,hQat hy,(hComm d y hy).symm.trans (congrArg q hEq)⟩

run_cmd recordBoundary "SAME_NATIVE_OVERLAP_RAYS_TANGENTS_AND_QUOTIENT"

end KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
