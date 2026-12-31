import KnotHolonomy.ProofExecution20261113.OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSecondRowAlongEachOrbitGivesAllFiniteTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualOrbitDerivativeProvidesTheWholeProjectedTransverseTest

universe u

theorem one_actual_orbit_derivative_provides_the_whole_projected_transverse_test :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    Measured S → S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let Hread := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] Hread)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let X := originalNativeSobolevSubmodule S 1 m;
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (incl : X → S.Configuration) (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X)
      (j₀ : ∀ q : P, ASDAdjoint.Fiber S.bundle q),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
  ∀ (B : X →L[ℝ] X →L[ℝ] Y)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →
    ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
    let F := fun z => T z + b • B z z + s z • G₁ z
    ∀ (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X),
      (∀ w, q (T (d w)) = -(E₀ w).val) →
      ∀ (B₀ : W →L[ℝ] X →L[ℝ] X)
        (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B₀ ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let flow := fun (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (A : Z × ℝ →L[ℝ] Z × ℝ) (z : Z) => (NormedSpace.exp A (z, 1)).1;
    let a := fun (ξ : W) (z : X) => flow ↥X (H ξ) z;
    let orbit := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let velocity := (2 : ℝ) • J₁;
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    Continuous incl → Function.Injective incl →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ((∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
          IsCompactOperator (fun ξ => B₀ ξ x) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • velocity x) ∧
              Function.Injective U ∧
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    (∀ y : Y, (π₀ y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
                    (∀ y : Y, π₀ y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) ∧
                    (∀ y : Y, π₀ y = 0 ↔ ∀ᵐ p ∂S.measure,
                      (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0) ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ᶠ p in 𝓝 (0 : W × ℝ), (WithLp.ofLp (F (orbit p x)).val).2 0 = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro K disk ν omega S hGeom hMeas hDom inter central G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  intro m Y hY V Hread Aall targetFrame hinj hread X W
    incl δ ρ j₀ hδ w₀ R₁ P₁ J₁ hfour hρ B L pairs hp hL hB hsym χ hχ
    i E G₁ Ω hΩ hlocal T b s hs F q Λ Tcorr hq hqB hFred hidx hcorr hrange
    f hf E₀ d hd B₀ H hH R flow a orbit velocity Both hi hi' D hdense ha
  have hrows :=
    OriginalThePhysicalSecondRowAlongEachOrbitGivesAllFiniteTests.the_physical_second_row_along_each_orbit_gives_all_finite_tests
      S hGeom Y hY Aall targetFrame hinj hread B P₁ J₁ L pairs hp hL hB hsym χ hχ
      G₁ Ω hΩ hlocal T b s hs q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ d hd
  refine Exists.imp ?_ hrows
  intro j hj
  refine And.imp_right (And.imp_right (And.imp_right ?_)) hj
  intro hpoint x hx A
  refine And.imp_right (And.imp_right (And.imp_right ?_)) (hpoint x hx)
  intro htests hstab hsmall
  let _ : CompleteSpace ↥X := by
    let _ := G.ambientT2
    let _ := G.ambientSecondCountable
    let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
    let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
    exact Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m)
  have horbit :=
    OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities.the_same_split_circle_and_the_vanishing_first_row_supply_all_actual_orbit_velocities
      S hGeom hMeas hDom W X d B₀ incl δ ρ j₀ hδ hfour hρ H hH x hi hi' hstab
      V Y q Λ T E₀ hd D hdense ha
  refine Exists.imp ?_ (htests B₀ velocity)
  intro T₀ hT₀
  refine Exists.imp ?_ hT₀
  intro U hU
  have hmotion := horbit.2.2 U hU.2.1
  refine ⟨hU.1, hU.2.1, hmotion.1, ?_⟩
  refine Exists.imp ?_ (hU.2.2 hsmall hmotion.1)
  intro J₀ hJ₀
  refine And.imp_right ?_ hJ₀
  intro he
  refine Exists.imp ?_ he
  intro e hdecomp
  refine And.imp_right (And.imp_right ?_) hdecomp
  intro hproj
  refine Exists.imp ?_ hproj
  intro π₀ hπ
  refine And.imp_right (And.imp_right (And.imp_right ?_)) hπ
  intro hzero
  refine And.imp_right (And.imp_right ?_) hzero
  intro hindex
  refine And.imp_right (And.imp_right ?_) hindex
  intro hfinite htest
  exact hfinite (hmotion.2.2 (fun z => (WithLp.ofLp (F z).val).2 0 = 0) htest)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    Measured S → S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let Hread := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] Hread)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let X := originalNativeSobolevSubmodule S 1 m;
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (incl : X → S.Configuration) (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X)
      (j₀ : ∀ q : P, ASDAdjoint.Fiber S.bundle q),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
  ∀ (B : X →L[ℝ] X →L[ℝ] Y)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →
    ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
    let F := fun z => T z + b • B z z + s z • G₁ z
    ∀ (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X),
      (∀ w, q (T (d w)) = -(E₀ w).val) →
      ∀ (B₀ : W →L[ℝ] X →L[ℝ] X)
        (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B₀ ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let flow := fun (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (A : Z × ℝ →L[ℝ] Z × ℝ) (z : Z) => (NormedSpace.exp A (z, 1)).1;
    let a := fun (ξ : W) (z : X) => flow ↥X (H ξ) z;
    let orbit := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let velocity := (2 : ℝ) • J₁;
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    Continuous incl → Function.Injective incl →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ((∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
          IsCompactOperator (fun ξ => B₀ ξ x) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • velocity x) ∧
              Function.Injective U ∧
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    (∀ y : Y, (π₀ y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
                    (∀ y : Y, π₀ y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) ∧
                    (∀ y : Y, π₀ y = 0 ↔ ∀ᵐ p ∂S.measure,
                      (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0) ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ᶠ p in 𝓝 (0 : W × ℝ), (WithLp.ofLp (F (orbit p x)).val).2 0 = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := one_actual_orbit_derivative_provides_the_whole_projected_transverse_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualOrbitDerivativeProvidesTheWholeProjectedTransverseTest
