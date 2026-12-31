import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFredholmRangeQuotientTestsOnlyTheFourPhysicalLoads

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
open WithLp

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheActualPureLoadsOfTheDenseCoreNeedFourLocalTests

universe u

private theorem same_four_terms
    {X Y H : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A Aall : Y →L[ℝ] H) (B : X → X → Y)
    (h : ∀ x z, A (B x z) = Aall (B x z)) (p z : Fin 4 → X) :
    A (∑ i, -B (p i) (z i)) = Aall (∑ i, -B (p i) (z i)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_neg, map_neg, h]

private theorem complete_of_carrier_closure
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Y : Submodule ℝ E) (C : Set E) (h : (Y : Set E) = closure C) :
    CompleteSpace Y := by
  have hc : IsClosed (Y : Set E) := by
    rw [h]
    exact isClosed_closure
  exact hc.completeSpace_coe

set_option maxHeartbeats 2000000 in
private theorem transport_dense_tests :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
      [SigmaCompactSpace P] [MeasurableSpace P] (μ : Measure P)
      (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (Form : Type u),
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (read : P → Form → NativePointRows) (regular selfDual : Form → Prop)
      (q : Y →L[ℝ] V) (D : Y →L[ℝ] Y) (A : Y →L[ℝ] H),
    A = Aall.comp D →
    (∀ y : Y, q y = 0 → A y = Aall y) →
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z : X, ∀ᵐ p ∂μ,
        (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
      ∀ x z : X, q (B x z) = 0 ∧ D (B x z) = B x z ∧ A (B x z) = Aall (B x z)) →
    (∃ S₀ : Set Y, Dense S₀ ∧ ∀ y ∈ S₀, ∃ F : Form,
      (∀ᵐ p ∂μ, targetFrame p (A y p) = read p F) ∧ regular F ∧ selfDual F) →
    ∀ (X Z : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [AddCommGroup Z] [Module ℝ Z]
      (P₁ J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P₁ (P₁ x) = P₁ x) →
      (∀ x, P₁ (J x) = J x) →
      (∀ x, J (P₁ x) = J x) →
      (∀ x, J (J x) = -P₁ x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P₁ x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (SX : Type) [NormedAddCommGroup SX] [NormedSpace ℝ SX]
        (Q₀ : SX →L[ℝ] H), Q₀.IsFredholm →
      let Good := fun m : P → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ B : X →L[ℝ] X →L[ℝ] Y,
      (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J z), B p (P₁ z))}
      ∀ Λ : V →ₗ[ℝ] ℝ, ell = Λ.comp q.toLinearMap →
      ∀ (U : Type) [AddCommGroup U] [Module ℝ U]
        (d : U →ₗ[ℝ] X) (E : U ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      (∀ x z : X, ∀ᵐ p ∂μ,
        (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
      T.range = Q₀.range.comap Aall.toLinearMap →
      (∀ y : Y, ∀ F : Form,
        (∀ᵐ p ∂μ, targetFrame p (Aall y p) = read p F) →
        regular F → selfDual F →
      ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : P → ℝ, Good ξ → ∃ (g : H) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((Aall y) q)) ∧
          (∀ i, P₁ (p i) = 0) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (Q₀ x) = 0) →
            π₀ (g - Aall (∑ i, -B (p i) (J (z i)))) = 0) →
      let V₁ := WithLp 2 (X × ℝ)
      ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
        (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
        (∀ v : V₁, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V₁ →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := by
  intro P _ _ _ _ μ Y _ _ _ V _ _ Form H Aall targetFrame read regular selfDual
    q D A hA heq hB hdense
    X Z _ _ _ _ _ P₁ J ι Q K hι hPP hPJ hJP hJJ
    T hT hi f ell hellT hf hfix hQ hK hfQ hfK SX _ _ Q₀ h₀ Good B hread pairs₀
    Λ hell U _ _ d E hd hpure hRange hloc
  obtain ⟨S₀, hS, htests⟩ := hdense
  have hb := hB X B hpure
  refine OriginalTheActualFredholmRangeQuotientTestsOnlyTheFourPhysicalLoads.the_actual_fredholm_range_quotient_tests_only_the_four_physical_loads
    X Y Z P₁ J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hQ hK hfQ hfK
    P μ SX Q₀ h₀ A B S₀ hread hS V q.toLinearMap Λ hell U d E hd
    (fun x z => (hb x z).1) Aall heq hRange ?_
  intro y hy x
  obtain ⟨F, hF, hreg, hsd⟩ := htests y hy
  have hDy : A y = Aall (D y) := by
    rw [hA, ContinuousLinearMap.comp_apply]
  rw [hDy] at hF
  obtain ⟨η, hη, hnear, hcut⟩ := hloc (D y) F hF hreg hsd x
  refine ⟨η, hη, hnear, ?_⟩
  intro ξ hξ
  obtain ⟨w, p, z, hw, hp, hkill⟩ := hcut ξ hξ
  refine ⟨w, p, z, ?_, hp, ?_⟩
  · rw [hDy]
    exact hw
  · intro W₀ _ _ π₀ hπ
    have hsum : A (∑ i, -B (p i) (J (z i))) = Aall (∑ i, -B (p i) (J (z i))) :=
      same_four_terms A Aall (fun a b => B a b)
        (fun a b => (hb a b).2.2) p (fun i => J (z i))
    exact (congrArg (fun t : H => π₀ (w - t)) hsum).trans (hkill W₀ π₀ hπ)

theorem only_the_actual_pure_loads_of_the_dense_core_need_four_local_tests :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    ∀ (X Z : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [AddCommGroup Z] [Module ℝ Z]
      (P₁ J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P₁ (P₁ x) = P₁ x) →
      (∀ x, P₁ (J x) = J x) →
      (∀ x, J (P₁ x) = J x) →
      (∀ x, J (J x) = -P₁ x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P₁ x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (SX : Type) [NormedAddCommGroup SX] [NormedSpace ℝ SX]
        (Q₀ : SX →L[ℝ] H), Q₀.IsFredholm →
      let Good := fun m : P → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ B : X →L[ℝ] X →L[ℝ] Y,
      (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J z), B p (P₁ z))}
      ∀ Λ : V →ₗ[ℝ] ℝ, ell = Λ.comp q.toLinearMap →
      ∀ (U : Type) [AddCommGroup U] [Module ℝ U]
        (d : U →ₗ[ℝ] X) (E : U ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      (∀ x z : X, ∀ᵐ p ∂S.measure,
        (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
      T.range = Q₀.range.comap Aall.toLinearMap →
      (∀ y : Y, ∀ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, targetFrame q ((Aall y) q) = read q F) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      (∀ᵐ q ∂μ,
        let V := TangentSpace (𝓡 4) q
        let Wq := ASDAdjoint.Fiber S.bundle q
        let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
          (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
        sd (F q) = F q) →
      ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : P → ℝ, Good ξ → ∃ (g : H) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((Aall y) q)) ∧
          (∀ i, P₁ (p i) = 0) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (Q₀ x) = 0) →
            π₀ (g - Aall (∑ i, -B (p i) (J (z i)))) = 0) →
      let V₁ := WithLp 2 (X × ℝ)
      ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
        (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
        (∀ v : V₁, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V₁ →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := by
  intro Knot disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro m Y hY V H Aall targetFrame hslots
  obtain ⟨q, _i, D, hsplit⟩ :=
    OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily.the_projected_faithful_target_supplies_its_whole_dense_test_family
      S hGeom m Y hY Aall targetFrame hslots
  refine ⟨q, hsplit.1, ?_⟩
  obtain ⟨A, hrows⟩ := hsplit.2.2.2.2.2.2.2.2.2
  intro g ad μ val VF smooth good read
  let regular := fun F : ASDClosedGraph.TwoForm S.bundle =>
    ∀ p : P, ∀ V W : VF, smooth V p → smooth W p →
      good (fun x => F x ![V x,W x]) p
  let selfDual := fun F : ASDClosedGraph.TwoForm S.bundle =>
    ∀ᵐ p ∂μ,
      let T := TangentSpace (𝓡 4) p
      let W := ASDAdjoint.Fiber S.bundle p
      let sd := fun U : T [⋀^Fin 2]→L[ℝ] W =>
        (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g p U)
      sd (F p) = F p
  let _ : SigmaCompactSpace P := by
    let _ := G.ambientT2
    let _ := G.ambientSecondCountable
    let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : CompleteSpace Y := by
    set_option maxHeartbeats 2000000 in
      exact complete_of_carrier_closure Y
        (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint m) hY
  set_option maxHeartbeats 2000000 in
    exact transport_dense_tests P μ Y V (ASDClosedGraph.TwoForm S.bundle)
      Aall targetFrame read regular selfDual q D A hrows.1 hrows.2.2.1
      hrows.2.2.2.2.1 hrows.2.2.2.2.2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    ∀ (X Z : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [AddCommGroup Z] [Module ℝ Z]
      (P₁ J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P₁ (P₁ x) = P₁ x) →
      (∀ x, P₁ (J x) = J x) →
      (∀ x, J (P₁ x) = J x) →
      (∀ x, J (J x) = -P₁ x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P₁ x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (SX : Type) [NormedAddCommGroup SX] [NormedSpace ℝ SX]
        (Q₀ : SX →L[ℝ] H), Q₀.IsFredholm →
      let Good := fun m : P → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ B : X →L[ℝ] X →L[ℝ] Y,
      (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J z), B p (P₁ z))}
      ∀ Λ : V →ₗ[ℝ] ℝ, ell = Λ.comp q.toLinearMap →
      ∀ (U : Type) [AddCommGroup U] [Module ℝ U]
        (d : U →ₗ[ℝ] X) (E : U ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      (∀ x z : X, ∀ᵐ p ∂S.measure,
        (WithLp.ofLp (targetFrame p (Aall (B x z) p))).1 = 0) →
      T.range = Q₀.range.comap Aall.toLinearMap →
      (∀ y : Y, ∀ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, targetFrame q ((Aall y) q) = read q F) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      (∀ᵐ q ∂μ,
        let V := TangentSpace (𝓡 4) q
        let Wq := ASDAdjoint.Fiber S.bundle q
        let sd := fun U : V [⋀^Fin 2]→L[ℝ] Wq =>
          (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
        sd (F q) = F q) →
      ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : P → ℝ, Good ξ → ∃ (g : H) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((Aall y) q)) ∧
          (∀ i, P₁ (p i) = 0) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (π₀ : H →L[ℝ] W₀), (∀ x, π₀ (Q₀ x) = 0) →
            π₀ (g - Aall (∑ i, -B (p i) (J (z i)))) = 0) →
      let V₁ := WithLp 2 (X × ℝ)
      ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
        (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
        (∀ v : V₁, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V₁ →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := only_the_actual_pure_loads_of_the_dense_core_need_four_local_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheActualPureLoadsOfTheDenseCoreNeedFourLocalTests
