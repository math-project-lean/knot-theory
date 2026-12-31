import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
import KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113 Filter
open scoped BigOperators Real InnerProductSpace _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisBallOverlapsAreRadiallyStableAndQuotientSaturated

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B883:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B837_B865_B876_B878_PARENTS"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4

private def complexNormal (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def angularPower (ν : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν

private theorem eq_of_axis_and_normal {p q : S4}
    (h0 : (p : E5) 0 = (q : E5) 0) (h1 : (p : E5) 1 = (q : E5) 1)
    (h2 : (p : E5) 2 = (q : E5) 2) (hz : complexNormal p = complexNormal q) : p = q := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · simpa [complexNormal] using congrArg Complex.re hz
  · simpa [complexNormal] using congrArg Complex.im hz

private theorem original_quotient_fibres (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν)
    (q : ContinuousMap S4 S4)
    (hRead : ∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ complexNormal (q p) = angularPower ν (complexNormal p)) :
    ∀ x y : S4, q x = q y ↔ ∃ k : ℕ, k < ν ∧
      y = RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * (2 * Real.pi / (ν : ℝ))) x := by
  obtain ⟨Q4,Q5,q3,q4,_,_,_,_,_,h5,_,_,_,hSphere,_,_,_,_,_,_,_,_,hFibre⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hPos hLt
  have hSame (p : S4) : q p = q4 p := by
    obtain ⟨h0,h1,h2,hz⟩ := hRead p
    obtain ⟨h50,h51,h52,h5z,_⟩ := h5 (p : E5)
    apply eq_of_axis_and_normal
    · rw [hSphere]
      exact h0.trans h50.symm
    · rw [hSphere]
      exact h1.trans h51.symm
    · rw [hSphere]
      exact h2.trans h52.symm
    · change complexNormal (q p : E5) = complexNormal (q4 p : E5)
      rw [hSphere]
      exact hz.trans h5z.symm
  intro x y
  rw [hSame x,hSame y]
  exact hFibre x y

private theorem rotation_multiples_preserve {V : Set S4} (a : ℝ)
    (hRot : MapsTo (RoundS4CyclicGeometry.sphereRotate a) V V) (k : ℕ) :
    MapsTo (RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * a)) V V := by
  induction k with
  | zero =>
      intro p hp
      simpa only [Nat.cast_zero,zero_mul,RoundS4CyclicGeometry.sphereRotate_zero] using hp
  | succ k ih =>
      intro p hp
      rw [Nat.cast_succ,add_mul,one_mul,← RoundS4CyclicGeometry.sphereRotate_add]
      exact ih (hRot hp)

private theorem small_chart_open (G : E4 → S4) (R : S4 → E4) {D X : Set E4}
    (hDOpen : IsOpen (G '' D)) (hRSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ R (G '' D))
    (hLeft : ∀ x ∈ D, R (G x) = x) (hRight : ∀ p ∈ G '' D, G (R p) = p)
    (hOpen : IsOpen X) (hSub : X ⊆ D) : IsOpen (G '' X) := by
  have heq : G '' X = (G '' D) ∩ R ⁻¹' X := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hSub hx,rfl⟩,?_⟩
      change R (G x) ∈ X
      rwa [hLeft x (hSub hx)]
    · rintro ⟨hp,hpX⟩
      exact ⟨R p,hpX,hRight p hp⟩
  rw [heq]
  exact hRSmooth.continuousOn.isOpen_inter_preimage hDOpen hOpen

run_cmd recordBoundary "SAME_QUOTIENT_FIBRES_ROTATION_AND_OPEN_CHART"

theorem the_original_axis_ball_overlaps_are_radially_stable_and_quotient_saturated :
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
        ∃ R : Bool → S → E4,
          (∀ c : Bool,
            IsOpen (G c '' D) ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (R c) (G c '' D) ∧
            (∀ x ∈ D, R c (G c x) = x ∧ ∃ hx : G c x ∈ T,
              axisProj ⟨G c x,hx⟩ = (axisChart c (base x) : S)) ∧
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
  intro e2 e4 e5 S Axis W radius normal normalRead basePart T z4 z5 power Q
    emb base scale readNormal radial ν ell hPos hLt
  obtain ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,hAxisSmooth,hAxisRead,
    hF,hAxis,hGsm,hGq,hTube⟩ :=
    OriginalNativeTubeTransitionsPreserveNormalRays.the_original_native_tube_transitions_preserve_normal_rays
      ν ell hPos hLt
  have hFibre := original_quotient_fibres ν ell hPos hLt q hqRead
  refine ⟨q,hT,axisProj,F,axisChart,hqOpen,hqSurj,hqRead,hFibre,hAxisSmooth,hAxisRead,
    hF,hAxis,?_⟩
  intro G
  refine ⟨hGsm,hGq,?_⟩
  intro ε hε hπ D V
  obtain ⟨hD,hV,R,hR,hLarge⟩ := hTube ε hε hπ
  refine ⟨hD,hV,R,hR,hLarge,?_⟩
  intro c d W₀ W₁ hOpen₀ hOpen₁ hSub₀ hSub₁ hScale₀ hScale₁ rotate hRotate₀ hRotate₁ U₀ U₁ O Φ
  let α : ℝ := 2 * Real.pi / (ν : ℝ)
  let rotS : S → S := RoundS4CyclicGeometry.sphereRotate α
  have hRotate (b : Bool) (x : E4) (hx : x ∈ D) :
      rotS (G b x) = G b (rotate x) :=
    (hGq b x ((show radius (readNormal x) < ε from hx).trans hπ)).2 α
  have hOpen (b : Bool) (X : Set E4) (hXOpen : IsOpen X) (hXSub : X ⊆ D) :
      IsOpen (G b '' X) :=
    small_chart_open (G b) (R b) (hR b).1 (hR b).2.1
      (fun x hx => ((hR b).2.2.1 x hx).1)
      (fun p hp => ((hR b).2.2.2.1 p hp).2) hXOpen hXSub
  have hU₀ : IsOpen U₀ := hOpen c W₀ hOpen₀ hSub₀
  have hU₁ : IsOpen U₁ := hOpen d W₁ hOpen₁ hSub₁
  have hSat (b : Bool) (X : Set E4) (hXSub : X ⊆ D) (hXRot : MapsTo rotate X X) :
      ∀ p ∈ G b '' X, ∀ p' : S, q p = q p' → p' ∈ G b '' X := by
    have hStep : MapsTo rotS (G b '' X) (G b '' X) := by
      rintro p ⟨x,hx,rfl⟩
      exact ⟨rotate x,hXRot hx,(hRotate b x (hXSub hx)).symm⟩
    intro p hp p' he
    obtain ⟨k,_,hk⟩ := (hFibre p p').mp he
    rw [hk]
    exact rotation_multiples_preserve α hStep k hp
  have hSat₀ := hSat c W₀ hSub₀ hRotate₀
  have hSat₁ := hSat d W₁ hSub₁ hRotate₁
  have hImage : G c '' O = U₀ ∩ U₁ := by
    ext p
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hy⟩
    · rintro ⟨⟨x,hx,hxp⟩,hp⟩
      refine ⟨x,⟨hx,?_⟩,hxp⟩
      change G c x ∈ U₁
      rwa [hxp]
  have hQuotImage : q '' (G c '' O) = (q '' U₀) ∩ (q '' U₁) := by
    rw [hImage]
    ext z
    constructor
    · rintro ⟨p,⟨hp₀,hp₁⟩,rfl⟩
      exact ⟨⟨p,hp₀,rfl⟩,⟨p,hp₁,rfl⟩⟩
    · rintro ⟨⟨p,hp,hq⟩,⟨p',hp',hq'⟩⟩
      exact ⟨p,⟨hp,hSat₁ p' hp' p (hq'.trans hq.symm)⟩,hq⟩
  have hO : IsOpen O := hOpen₀.inter (hU₁.preimage (hGsm c).continuous)
  have hLargeSub : O ⊆ D ∩ G c ⁻¹' (G d '' D) :=
    fun _ hx => ⟨hSub₀ hx.1,Set.image_mono hSub₁ hx.2⟩
  have hΦSmooth : ContDiffOn ℝ ∞ Φ O := (hLarge c d).2.1.mono hLargeSub
  have hΦ : MapsTo Φ O W₁ := by
    intro x hx
    obtain ⟨y,hy,hyEq⟩ := hx.2
    have hxy : Φ x = y :=
      (congrArg (R d) hyEq).symm.trans ((hR d).2.2.1 y (hSub₁ hy)).1
    exact hxy.symm ▸ hy
  have hBack (x : E4) (hx : x ∈ O) : G d (Φ x) = G c x :=
    ((hLarge c d).2.2.1 x (hLargeSub hx)).2.1
  have hRotEq (x : E4) (hx : x ∈ O) : G d (rotate (Φ x)) = G c (rotate x) := by
    calc
      _ = rotS (G d (Φ x)) := (hRotate d (Φ x) (hSub₁ (hΦ hx))).symm
      _ = rotS (G c x) := congrArg rotS (hBack x hx)
      _ = _ := hRotate c x (hSub₀ hx.1)
  have hRotMap : MapsTo rotate O O := by
    intro x hx
    exact ⟨hRotate₀ hx.1,⟨rotate (Φ x),hRotate₁ (hΦ hx),hRotEq x hx⟩⟩
  have hΦRot (x : E4) (hx : x ∈ O) : Φ (rotate x) = rotate (Φ x) :=
    (congrArg (R d) (hRotEq x hx)).symm.trans
      ((hR d).2.2.1 _ (hSub₁ (hRotate₁ (hΦ hx)))).1
  refine ⟨hU₀,hU₁,hSat₀,hSat₁,hImage,hQuotImage,hO,hΦSmooth,hΦ,hRotMap,hΦRot,?_⟩
  intro x hx
  obtain ⟨_,hxBack,_,_,hDeriv,hScale⟩ := (hLarge c d).2.2.1 x (hLargeSub hx)
  refine ⟨hxBack,hDeriv,?_⟩
  intro t ht
  obtain ⟨hStep,hComm⟩ := hScale t ht
  refine ⟨⟨hScale₀ x hx.1 t ht,?_⟩,hComm⟩
  exact ⟨scale t (Φ x),hScale₁ (Φ x) (hΦ hx) t ht,
    (congrArg (G d) hComm).symm.trans ((hLarge c d).2.2.1 _ hStep).2.1⟩

run_cmd recordBoundary "SAME_SATURATED_OVERLAP_AND_RADIAL_RESTRICTION"

end KnotHolonomy.ProofExecution20261113.OriginalAxisBallOverlapsAreRadiallyStableAndQuotientSaturated
