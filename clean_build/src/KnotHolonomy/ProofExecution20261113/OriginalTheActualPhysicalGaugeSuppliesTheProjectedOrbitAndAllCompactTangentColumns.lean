import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighGaugeBracketIsCompactAndActsAtBothPhysicalPoints
import KnotHolonomy.ProofExecution20261113.OriginalOneActualOrbitDerivativeProvidesTheWholeProjectedTransverseTest

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 183000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000

attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeSuppliesTheProjectedOrbitAndAllCompactTangentColumns

universe u

theorem the_actual_physical_gauge_supplies_the_projected_orbit_and_all_compact_tangent_columns :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S → S.OriginalDomainGaugeAdmissionOutput →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let NativeX := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : NativeX p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : NativeX p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let m := S.order;
        let X := NativeX 1 m;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (jEnd : Tensor 0), SmoothTensor ad jEnd → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 jEnd →
          (∀ p : P, ‖jEnd p 0‖ = 1) → ∀ aH : X, Phys 1 m aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let Rend := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let cutoff := fun (e : Bool) (q : P) => @ite ℝ (q ∈ Rend e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => cutoff true q • jEnd q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (NativeX 0 (m+1) × ℝ) →L[ℝ] X)
    (bracket : (NativeX 0 (m+1) × ℝ) →L[ℝ] X →L[ℝ] X)
    (H : (NativeX 0 (m+1) × ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] (X × ℝ))),
    (∀ (u : Core 0 (m+1)) (x : NativeX 0 (m+1)), x.val = coreJet 0 (m+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 m (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : NativeX 0 (m+1) × ℝ) (a : X) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (m+1) z.1 (x - z.2 • cR) → Phys 1 m a y →
      ∃ b : Tensor 1, Phys 1 m (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl →
      (∀ (a : X) (t : Tensor 1), Phys 1 m a t → read (incl a) (β+t)) →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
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
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (jEnd q 0) s) ∧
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
  let Ecut := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (Ecut (f t))) ∧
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
      ∀ E₀ : W ≃L[ℝ] Λ.ker,
      (∀ w, q (T (dA w)) = -(E₀ w).val) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let orbit := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let velocity := (2 : ℝ) • J₁;
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ((∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -dA p.1) ∧
              (∀ p, U p = bracket p.1 x - dA p.1 + p.2 • velocity x) ∧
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
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hDom hRegular
    Tensor Core coreJet NativeX enc Phys m X β DA jEnd hj hOrb hj0 aH haH
    endMap height domain Rend cutoff cR hcR dA bracket H hGrad hBracket hH read incl hi hiInj hIncl
  have hGauge :=
    OriginalTheSameHighGaugeBracketIsCompactAndActsAtBothPhysicalPoints.the_same_high_gauge_bracket_is_compact_and_acts_at_both_physical_points
      S hGeom hM hRegular β DA jEnd hj hOrb hj0 aH haH hcR dA bracket H
      hGrad hBracket hH incl hi hIncl
  intro inter central Y hY V Hread Aall targetFrame hinj hread W
    δ ρ hδ w₀ R₁ P₁ J₁ hfour hρ B L pairs hp hL hB hsym χ hχ
    i Ecut G₁ Ω hΩ hlocal T b s hs F q Λ Tcorr hq hqB hFred hidx hcorr hrange
    f hf E₀ hd R a orbit velocity
  have hOrbit :=
    OriginalOneActualOrbitDerivativeProvidesTheWholeProjectedTransverseTest.one_actual_orbit_derivative_provides_the_whole_projected_transverse_test
      S hGeom hM hDom Y hY Aall targetFrame hinj hread incl δ ρ (fun q => jEnd q 0)
      hδ hfour hρ B L pairs hp hL hB hsym χ hχ G₁ Ω hΩ hlocal T b s hs
      q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ dA hd bracket H hH
      hi hiInj (Set.univ : Set W) dense_univ (fun ξ _ => hGauge.2 ξ)
  refine Exists.imp ?_ hOrbit
  intro j hjoint
  refine And.imp_right (And.imp_right (And.imp_right ?_)) hjoint
  intro hpoint x hx A
  refine And.imp_right (And.imp_right (And.imp_right ?_)) (hpoint x hx)
  intro htest hstab
  exact htest hstab (hGauge.1 x)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S → S.OriginalDomainGaugeAdmissionOutput →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let NativeX := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : NativeX p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : NativeX p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let m := S.order;
        let X := NativeX 1 m;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (jEnd : Tensor 0), SmoothTensor ad jEnd → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 jEnd →
          (∀ p : P, ‖jEnd p 0‖ = 1) → ∀ aH : X, Phys 1 m aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let Rend := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let cutoff := fun (e : Bool) (q : P) => @ite ℝ (q ∈ Rend e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => cutoff true q • jEnd q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (NativeX 0 (m+1) × ℝ) →L[ℝ] X)
    (bracket : (NativeX 0 (m+1) × ℝ) →L[ℝ] X →L[ℝ] X)
    (H : (NativeX 0 (m+1) × ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] (X × ℝ))),
    (∀ (u : Core 0 (m+1)) (x : NativeX 0 (m+1)), x.val = coreJet 0 (m+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 m (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : NativeX 0 (m+1) × ℝ) (a : X) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (m+1) z.1 (x - z.2 • cR) → Phys 1 m a y →
      ∃ b : Tensor 1, Phys 1 m (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl →
      (∀ (a : X) (t : Tensor 1), Phys 1 m a t → read (incl a) (β+t)) →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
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
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (jEnd q 0) s) ∧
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
  let Ecut := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (Ecut (f t))) ∧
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
      ∀ E₀ : W ≃L[ℝ] Λ.ker,
      (∀ w, q (T (dA w)) = -(E₀ w).val) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let orbit := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let velocity := (2 : ℝ) • J₁;
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ((∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -dA p.1) ∧
              (∀ p, U p = bracket p.1 x - dA p.1 + p.2 • velocity x) ∧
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
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := the_actual_physical_gauge_supplies_the_projected_orbit_and_all_compact_tangent_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeSuppliesTheProjectedOrbitAndAllCompactTangentColumns
