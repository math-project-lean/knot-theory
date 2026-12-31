import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.OneSmallCurvatureRadiusClosesAllSymmetryRestrictedCoulombGraphsAndTheirCompactFibres

universe u


private theorem conjugated_reading_of_curvatures {Ω Q V Idx : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (read : V → Ω → Idx → Idx → Q)
    (f g : V) (Fₐ Fᵦ : Ω → Idx → Idx → Q) (transport : Ω → Q → Q)
    (hreadₐ : ∀ᵐ p ∂μ, ∀ i j, read f p i j = Fₐ p i j)
    (hreadᵦ : ∀ᵐ p ∂μ, ∀ i j, read g p i j = Fᵦ p i j)
    (hcurv : ∀ᵐ p ∂μ, ∀ i j, Fᵦ p i j = transport p (Fₐ p i j)) :
    ∀ᵐ p ∂μ, ∀ i j, read g p i j = transport p (read f p i j) := by
  filter_upwards [hreadₐ, hreadᵦ, hcurv] with p hₐ hᵦ hconj
  intro i j
  rw [hᵦ i j, hconj i j, hₐ i j]

private theorem rotation_bound_on_unit_rows {X V : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup V]
    (Rot : (Fin 4 → X) × V → V) {c : ℝ} (hc : 0 ≤ c)
    (hRot : ∀ v f, ‖Rot (v, f)‖ ≤ c * ‖v‖ ^ 2 * ‖f‖)
    (v : Fin 4 → X) (f : V) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖Rot (v, f)‖ ≤ c * ‖f‖ := by
  have hnorm : ‖v‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr hv
  have hsq : ‖v‖ ^ 2 ≤ 1 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul hnorm hnorm (norm_nonneg v) zero_le_one
  calc
    ‖Rot (v, f)‖ ≤ c * ‖v‖ ^ 2 * ‖f‖ := hRot v f
    _ ≤ (c * 1) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (norm_nonneg f)
    _ = c * ‖f‖ := by rw [mul_one]

private theorem strict_action_margin {U V G : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    (F : U → V) (act : G → U → U) (Ker : Set U) {δ ε c : ℝ} (hc : 0 ≤ c)
    (hsmall : ∀ b ∈ Ker ∩ Metric.closedBall (0 : U) δ, ∀ η : ℝ,
      η ≤ ε → ‖F b‖ ≤ c * η → ‖b‖ ≤ 2 * c * η ∧ ‖b‖ < δ / 2)
    (a : U) (x : G) (hcontrol : ‖F (act x a)‖ ≤ c * ‖F a‖)
    (hker : act x a ∈ Ker) (hball : ‖act x a‖ ≤ δ)
    (η : ℝ) (hη : ‖F a‖ ≤ η) (hε : η ≤ ε) :
    ‖act x a‖ ≤ 2 * c * η ∧ ‖act x a‖ < δ / 2 := by
  have hmem : act x a ∈ Ker ∩ Metric.closedBall (0 : U) δ := by
    refine ⟨hker, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  exact hsmall _ hmem η hε (hcontrol.trans (mul_le_mul_of_nonneg_left hη hc))

private theorem closed_action_relation {U G : Type*} [NormedAddCommGroup U]
    [TopologicalSpace G] (act : G → U → U)
    (hact : Continuous (fun p : G × U => act p.1 p.2))
    (D : Set U) (S : Set G) (Ker : Set U) (δ : ℝ)
    (hD : IsClosed D) (hS : IsClosed S) (hKer : IsClosed Ker) :
    IsClosed {p : U × U × G |
      p.1 ∈ D ∧ p.2.2 ∈ S ∧ p.2.1 = act p.2.2 p.1 ∧
        p.2.1 ∈ Ker ∧ ‖p.2.1‖ ≤ δ} := by
  have ha : Continuous (fun p : U × U × G => p.1) := continuous_fst
  have hb : Continuous (fun p : U × U × G => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hx : Continuous (fun p : U × U × G => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hAct : Continuous (fun p : U × U × G => act p.2.2 p.1) :=
    hact.comp (hx.prodMk ha)
  change IsClosed
    ((Prod.fst ⁻¹' D) ∩ (((fun p : U × U × G => p.2.2) ⁻¹' S) ∩
      ({p : U × U × G | p.2.1 = act p.2.2 p.1} ∩
        (((fun p : U × U × G => p.2.1) ⁻¹' Ker) ∩
          {p : U × U × G | ‖p.2.1‖ ≤ δ}))))
  exact (hD.preimage ha).inter ((hS.preimage hx).inter
    ((isClosed_eq hb hAct).inter
      ((hKer.preimage hb).inter (isClosed_le hb.norm continuous_const))))

private theorem solution_projection_and_fibres {U G : Type*} [NormedAddCommGroup U]
    [TopologicalSpace G] (act : G → U → U) (D : Set U) (S : Set G)
    (Ker : Set U) (δ : ℝ) (sol : U → G → Prop)
    (hsol : ∀ a ∈ D, ∀ x, sol a x ↔ x ∈ S ∧ act x a ∈ Ker ∧ ‖act x a‖ ≤ δ)
    (relation : Set (U × U × G))
    (hrelation : ∀ a b x, (a, b, x) ∈ relation ↔
      a ∈ D ∧ x ∈ S ∧ b = act x a ∧ b ∈ Ker ∧ ‖b‖ ≤ δ)
    (hclosed : IsClosed (Prod.fst '' relation))
    (hcompact : ∀ B : Set U, IsCompact B → IsCompact (relation ∩ Prod.fst ⁻¹' B)) :
    IsClosed {a | a ∈ D ∧ ∃ x, sol a x} ∧
      ∀ B : Set U, IsCompact B →
        IsCompact {p : U × G | p.1 ∈ B ∧ p.1 ∈ D ∧ sol p.1 p.2} := by
  constructor
  · have heq : Prod.fst '' relation = {a | a ∈ D ∧ ∃ x, sol a x} := by
      ext a
      constructor
      · rintro ⟨⟨a', b, x⟩, h, rfl⟩
        obtain ⟨ha, hx, rfl, hb, hn⟩ := (hrelation a' b x).mp h
        exact ⟨ha, x, (hsol a' ha x).mpr ⟨hx, hb, hn⟩⟩
      · rintro ⟨ha, x, hx⟩
        obtain ⟨hxS, hb, hn⟩ := (hsol a ha x).mp hx
        exact ⟨(a, act x a, x), (hrelation a _ x).mpr ⟨ha, hxS, rfl, hb, hn⟩, rfl⟩
    rw [← heq]
    exact hclosed
  · intro B hB
    let project : U × U × G → U × G := fun p => (p.1, p.2.2)
    have hproject : Continuous project :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have heq : project '' (relation ∩ Prod.fst ⁻¹' B) =
        {p : U × G | p.1 ∈ B ∧ p.1 ∈ D ∧ sol p.1 p.2} := by
      ext p
      constructor
      · rintro ⟨⟨a, b, x⟩, ⟨h, haB⟩, rfl⟩
        obtain ⟨ha, hx, rfl, hb, hn⟩ := (hrelation a b x).mp h
        exact ⟨haB, ha, (hsol a ha x).mpr ⟨hx, hb, hn⟩⟩
      · rintro ⟨haB, ha, hx⟩
        obtain ⟨hxS, hb, hn⟩ := (hsol p.1 ha p.2).mp hx
        exact ⟨(p.1, act p.2 p.1, p.2),
          ⟨(hrelation p.1 _ p.2).mpr ⟨ha, hxS, rfl, hb, hn⟩, haB⟩, rfl⟩
    rw [← heq]
    exact (hcompact B hB).image hproject

theorem actual_curvature_conjugation_and_row_recovery_close_every_small_solution_set_with_a_strict_margin :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    let U := Fin 3 → H
    let G₀ := Fin 4 → Y₀
    let Z₀ := closure Z
    let reg := fun (a : U) => ∀ i, a i ∈ Z₀
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let V₀ := Fin 3 → Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 μ
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    ∀ R : H →L[ℝ] H,
    let T := closure S
      let unit := fun (x : G₀) => (∀ k, x k ∈ T) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      let fit := fun (x : G₀) (a b : U) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p
      ∀ act : G₀ → U → U, Continuous (fun p : G₀ × U => act p.1 p.2) →
        (∀ x, unit x → ∀ k, ‖(x k).1‖ ≤ 1) →
        (∀ x a, unit x → reg a → reg (act x a) ∧ fit x a (act x a)) →
        (∀ x a b, unit x → reg a → reg b → fit x a b →
          (∀ᵐ p ∂μ, ∀ i j, curv b p i j = val x p * curv a p i j * star (val x p) ∧
            ‖curv b p i j‖ = ‖curv a p i j‖)) →
        let Ker := {x : U | ∀ i, x i ∈ Z₀ ∧ R (x i) = 0}
        ∀ (F : U → V₀) (Rot : (Fin 4 → X) × V₀ → V₀) (c : ℝ), 0 < c →
        (Continuous F ∧ (∀ a, reg a → ∀ᵐ p ∂μ, ∀ i j, read (F a) p i j = curv a p i j)) →
        (∀ v f, ‖Rot (v,f)‖ ≤ c * ‖v‖ ^ 2 * ‖f‖) →
        (∀ (v : Fin 4 → X) (f h : V₀), h = Rot (v,f) ↔
          ∀ᵐ p ∂μ, ∀ i j, read h p i j =
            quat (fun k => ext (v k) p) * read f p i j * star (quat (fun k => ext (v k) p))) →
        (∀ r : ℝ, 0 < r →
          ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * c * ε < δ / 2 ∧
            let A₀ := Ker ∩ Metric.closedBall (0 : U) δ
            (∀ x ∈ A₀, ∀ η : ℝ, η ≤ ε → ‖F x‖ ≤ c * η →
              ‖x‖ ≤ 2 * c * η ∧ ‖x‖ < δ / 2) ∧
            (∀ (b : ℕ → U) (y : V₀), (∀ n, b n ∈ A₀) → Tendsto (fun n => F (b n)) atTop (𝓝 y) →
              ∃ z ∈ A₀, Tendsto b atTop (𝓝 z) ∧ F z = y)) →
        (∀ (A₀ : Set U) (δ : ℝ), (∀ b ∈ A₀, ‖b‖ ≤ δ) →
        (∀ (b : ℕ → U) (y : V₀), (∀ n, b n ∈ A₀) → Tendsto (fun n => F (b n)) atTop (𝓝 y) →
          ∃ z ∈ A₀, Tendsto b atTop (𝓝 z) ∧ F z = y) →
        ∀ ℛ : Set (U × U × G₀), IsClosed ℛ →
        (∀ a b x, (a,b,x) ∈ ℛ → b ∈ A₀ ∧
          F b = Rot ((fun i => (x i).1), F a) ∧
          (∀ i, x i ∈ T ∧ ‖(x i).1‖ ≤ 1) ∧
          (∀ i, a i ∈ Z₀ ∧ b i ∈ Z₀) ∧
          (∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p)) →
        IsClosed (Prod.fst '' ℛ) ∧
        ∀ K₀ : Set U, IsCompact K₀ → IsCompact (ℛ ∩ Prod.fst ⁻¹' K₀)) →
        (∀ x a, unit x → reg a → ‖F (act x a)‖ ≤ c * ‖F a‖) ∧
        ∀ r : ℝ, 0 < r →
          ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * c * ε < δ / 2 ∧
            (∀ a x, reg a → unit x → act x a ∈ Ker → ‖act x a‖ ≤ δ →
              ∀ η : ℝ, ‖F a‖ ≤ η → η ≤ ε →
                ‖act x a‖ ≤ 2 * c * η ∧ ‖act x a‖ < δ / 2) ∧
            ∀ (D₀ : Set U) (G₁ : Set G₀), IsClosed D₀ → IsClosed G₁ →
              (∀ a ∈ D₀, reg a) → (∀ x ∈ G₁, unit x) →
              let sol := fun (a : U) x => x ∈ G₁ ∧
                (∀ i, R (act x a i) = 0) ∧ ‖act x a‖ ≤ δ
              IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} ∧
              ∀ B₀ : Set U, IsCompact B₀ →
                IsCompact {p : U × G₀ | p.1 ∈ B₀ ∧ p.1 ∈ D₀ ∧ sol p.1 p.2} := by
  intro E e V jet B μ H K X ext Z Q₀ quat Y₀ val slot dx A curv U G₀ Z₀ reg
    d grad S V₀ read R T unit fit act hact hunit hfit hcurv Ker F Rot c hc hF hRot hread
    hrecovery hproper
  have hrotate (x : G₀) (a : U) (hx : unit x) (ha : reg a) :
      F (act x a) = Rot ((fun i => (x i).1), F a) := by
    obtain ⟨hb, hab⟩ := hfit x a hx ha
    have hconj : ∀ᵐ p ∂μ, ∀ i j, curv (act x a) p i j =
        val x p * curv a p i j * star (val x p) := by
      filter_upwards [hcurv x a (act x a) hx ha hb hab] with p hp
      exact fun i j => (hp i j).1
    apply (hread (fun i => (x i).1) (F a) (F (act x a))).mpr
    change ∀ᵐ p ∂μ, ∀ i j,
      read (F (act x a)) p i j = val x p * read (F a) p i j * star (val x p)
    exact @conjugated_reading_of_curvatures E Q₀ V₀ (Fin 3) _ μ read
      (F a) (F (act x a)) (curv a) (curv (act x a))
      (fun p q => val x p * q * star (val x p)) (hF.2 a ha) (hF.2 _ hb) hconj
  have hcontrol (x : G₀) (a : U) (hx : unit x) (ha : reg a) :
      ‖F (act x a)‖ ≤ c * ‖F a‖ := by
    rw [hrotate x a hx ha]
    exact rotation_bound_on_unit_rows Rot hc.le hRot (fun i => (x i).1) (F a)
      (hunit x hx)
  refine ⟨hcontrol, ?_⟩
  intro r hr
  obtain ⟨δ, ε, hδ, hδr, hε, hmargin, hsmall, hrecover⟩ := hrecovery r hr
  refine ⟨δ, ε, hδ, hδr, hε, hmargin, ?_, ?_⟩
  · intro a x ha hx hb hn η hη hηε
    exact strict_action_margin F act Ker hc.le hsmall a x (hcontrol x a hx ha)
      hb hn η hη hηε
  · intro D₀ G₁ hD hG hDreg hGunit sol
    let A₀ := Ker ∩ Metric.closedBall (0 : U) δ
    have hKer : IsClosed Ker := by
      have hset : Ker = ⋂ i : Fin 3, {b : U | b i ∈ Z₀ ∧ R (b i) = 0} := by
        ext b
        change (∀ i : Fin 3, b i ∈ Z₀ ∧ R (b i) = 0) ↔ _
        constructor
        · intro hb
          exact Set.mem_iInter.mpr (fun i => hb i)
        · intro hb i
          exact Set.mem_iInter.mp hb i
      rw [hset]
      refine isClosed_iInter fun i => ?_
      exact (isClosed_closure.preimage (continuous_apply i)).inter
        (isClosed_eq (R.continuous.comp (continuous_apply i)) continuous_const)
    let ℛ : Set (U × U × G₀) :=
      {p | p.1 ∈ D₀ ∧ p.2.2 ∈ G₁ ∧ p.2.1 = act p.2.2 p.1 ∧
        p.2.1 ∈ Ker ∧ ‖p.2.1‖ ≤ δ}
    have hℛ : IsClosed ℛ :=
      closed_action_relation act hact D₀ G₁ Ker δ hD hG hKer
    have hAnorm : ∀ b ∈ A₀, ‖b‖ ≤ δ := by
      intro b hb
      simpa [Metric.mem_closedBall, dist_zero_right] using hb.2
    have hdata : ∀ a b x, (a, b, x) ∈ ℛ → b ∈ A₀ ∧
        F b = Rot ((fun i => (x i).1), F a) ∧
        (∀ i, x i ∈ T ∧ ‖(x i).1‖ ≤ 1) ∧
        (∀ i, a i ∈ Z₀ ∧ b i ∈ Z₀) ∧ fit x a b := by
      intro a b x h
      change a ∈ D₀ ∧ x ∈ G₁ ∧ b = act x a ∧ b ∈ Ker ∧ ‖b‖ ≤ δ at h
      obtain ⟨haD, hxG, rfl, hb, hn⟩ := h
      have ha := hDreg a haD
      have hx := hGunit x hxG
      have hactFit := (hfit x a hx ha).2
      have hBclosed : act x a ∈ Metric.closedBall (0 : U) δ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hn
      have hReg : ∀ i, a i ∈ Z₀ ∧ act x a i ∈ Z₀ := fun i => ⟨ha i, (hb i).1⟩
      have hGaugeRows : ∀ i, x i ∈ T ∧ ‖(x i).1‖ ≤ 1 := fun i => ⟨hx.1 i, hunit x hx i⟩
      exact ⟨⟨hb, hBclosed⟩, hrotate x a hx ha, hGaugeRows, hReg, hactFit⟩
    obtain ⟨hclosed, hcompact⟩ := hproper A₀ δ hAnorm hrecover ℛ hℛ hdata
    have hsol : ∀ a ∈ D₀, ∀ x, sol a x ↔
        x ∈ G₁ ∧ act x a ∈ Ker ∧ ‖act x a‖ ≤ δ := by
      intro a ha x
      constructor
      · rintro ⟨hx, hRx, hn⟩
        have hb := (hfit x a (hGunit x hx) (hDreg a ha)).1
        exact ⟨hx, fun i => ⟨hb i, hRx i⟩, hn⟩
      · rintro ⟨hx, hb, hn⟩
        exact ⟨hx, fun i => (hb i).2, hn⟩
    exact solution_projection_and_fibres act D₀ G₁ Ker δ sol hsol ℛ
      (fun _ _ _ => Iff.rfl) hclosed hcompact

end KnotHolonomy.ProofExecution20261113.OneSmallCurvatureRadiusClosesAllSymmetryRestrictedCoulombGraphsAndTheirCompactFibres
