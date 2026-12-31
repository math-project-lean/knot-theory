import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
import KnotHolonomy.ProofExecution20261113.OriginalOneInjectiveMovingOrbitSuppliesItsOrdinaryIndexAndFiniteTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection

universe u

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

private theorem frame_zero_iff {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (b : Lp (NativeCoordinate 2) 2 μ) (t : P → NativePointRows)
    (h : ∀ᵐ p ∂μ, (WithLp.ofLp (t p)).2 = b p) :
    b = 0 ↔ ∀ᵐ p ∂μ, (WithLp.ofLp (t p)).2 = 0 := by
  have hrow : (fun p => (WithLp.ofLp (t p)).2) =ᵐ[μ] ⇑b := h
  have hz := Lp.coeFn_zero (NativeCoordinate 2) 2 μ
  constructor
  · intro hb
    rw [hb] at hrow
    exact hrow.trans hz
  · intro ht
    have ht' : (fun p => (WithLp.ofLp (t p)).2) =ᵐ[μ] (fun _ => 0) := ht
    exact Lp.ext ((hrow.symm.trans ht').trans hz.symm)

private theorem actual_projection :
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
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    ∀ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ∀ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) →
                    (∀ y : Y, (π₀ y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
                    (∀ y : Y, π₀ y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0) ∧
                    (∀ y : Y, π₀ y = 0 ↔ ∀ᵐ p ∂S.measure,
                      (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY V H Aall targetFrame _hinj hread q hq
  have htarget :=
    OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily.the_projected_faithful_target_supplies_its_whole_dense_test_family
      S hGeom m Y hY Aall targetFrame hread
  refine Exists.elim htarget ?_
  intro q' hsection
  refine Exists.elim hsection ?_
  intro j hprojector
  refine Exists.elim hprojector ?_
  intro D₀ hdata
  have hq' := hdata.1
  have hj := hdata.2.1
  have hsplit := hdata.2.2.1
  have hD := hdata.2.2.2.1
  have hval := hdata.2.2.2.2.1
  have hzero := hdata.2.2.2.2.2.2.2.2.1
  have heq (y : Y) : q y = q' y := Subtype.ext ((hq y).trans (hq' y).symm)
  have hs (v : V) : q (j v) = v := (heq (j v)).trans (hsplit v)
  refine ⟨j, hj, hs, ?_⟩
  intro π₀ hπ
  have hproj (y : Y) : (π₀ y).val = D₀ y :=
    (hπ y).trans ((congrArg (fun v : V => y - j v) (heq y)).trans (hD y).symm)
  have hkernel (y : Y) : π₀ y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0 := by
    have hv : π₀ y = 0 ↔ (π₀ y).val = 0 :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    exact hv.trans ((congrArg (fun z : Y => z = 0) (hproj y)).to_iff.trans (hzero y))
  refine ⟨?_, hkernel, ?_⟩
  · intro y
    exact (congrArg (fun z : Y => z.val) (hproj y)).trans (hval y)
  intro y
  refine (hkernel y).trans (frame_zero_iff S.measure ((WithLp.ofLp y.val).2 0)
    (fun p => targetFrame p (Aall y p)) ?_)
  exact (hread y).mono fun _ hp => congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) hp

private theorem insert_rows_in_chart :
  ∀ (X Y V W : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
  ∀ (B : X →L[ℝ] X →L[ℝ] Y) (P₁ J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J z), B a (P₁ z))) →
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
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X),
      (∀ w, q (T (d w)) = -(E₀ w).val) →
      ∀ (Ins : (V →L[ℝ] Y) → Prop) (Slot Null Phys : (Y →L[ℝ] q.ker) → Prop),
      (∃ j : V →L[ℝ] Y, Ins j ∧ (∀ v, q (j v) = v) ∧
        ∀ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) →
          Slot π₀ ∧ Null π₀ ∧ Phys π₀) →
      ∃ j : V →L[ℝ] Y, Ins j ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    Slot π₀ ∧ Null π₀ ∧ Phys π₀ ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro X Y V W _ _ _ _ _ _ _ _ _ _ _ _
    B P₁ J L pairs hp hL hB hsym χ hχ i E G₁ Ω hΩ hlocal T b s hs F
    q Λ Tcorr hqB hFred hidx hcorr hrange f hf E₀ d hd Ins Slot Null Phys hsection
  refine Exists.elim hsection ?_
  intro j hj
  have hsplit := hj.2.1
  have hchart :=
    OriginalOneInjectiveMovingOrbitSuppliesItsOrdinaryIndexAndFiniteTests.one_injective_moving_orbit_supplies_its_ordinary_index_and_finite_tests
      X Y B P₁ J L pairs hp hL hB hsym χ hχ G₁ Ω hΩ hlocal T b s hs
      V q j Λ Tcorr hsplit hqB hFred hidx hcorr hrange
  refine ⟨j, hj.1, hsplit, hchart.1, ?_⟩
  intro x hx A
  have hpoint := hchart.2 x hx
  refine ⟨hpoint.1, hpoint.2.1, hpoint.2.2.1, ?_⟩
  intro B₀ j₀
  have hsign (ξ : W) : (q.comp T) (-d ξ) = (E₀ ξ).val := by
    rw [ContinuousLinearMap.comp_apply, map_neg, map_neg, hd, neg_neg]
  have htests := hpoint.2.2.2 W f hf E₀ d B₀ j₀ hsign
  refine Exists.elim htests ?_
  intro T₀ horbit
  refine Exists.elim horbit ?_
  intro U hmove
  refine ⟨T₀, U, hmove.1, hmove.2.1, ?_⟩
  intro hsmall hu
  have hrepair := hmove.2.2 hsmall hu
  refine Exists.elim hrepair ?_
  intro J₀ hfinite
  refine ⟨J₀, hfinite.1, ?_⟩
  refine Exists.elim hfinite.2 ?_
  intro e he
  refine ⟨e, he.1, he.2.1, ?_⟩
  refine Exists.elim he.2.2 ?_
  intro π₀ hπ
  have hrows := hj.2.2 π₀ hπ.1
  exact ⟨π₀, hπ.1, hπ.2.1, hrows.1, hrows.2.1, hrows.2.2, hπ.2.2⟩

private theorem submodule_chart :
  ∀ (DX DY DV DZ : Type)
    [NormedAddCommGroup DX] [InnerProductSpace ℝ DX]
    [NormedAddCommGroup DY] [InnerProductSpace ℝ DY]
    [NormedAddCommGroup DV] [InnerProductSpace ℝ DV]
    [NormedAddCommGroup DZ] [NormedSpace ℝ DZ]
    (X : Submodule ℝ DX) (Y : Submodule ℝ DY) (V : Submodule ℝ DV) (Z : Submodule ℝ DZ)
    [CompleteSpace ↥X] [CompleteSpace ↥Y] [CompleteSpace ↥V] [CompleteSpace ↥Z],
  let W := ↥Z × ℝ
  ∀ (B : X →L[ℝ] X →L[ℝ] Y) (P₁ J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J z), B a (P₁ z))) →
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
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X),
      (∀ w, q (T (d w)) = -(E₀ w).val) →
      ∀ (Ins : (V →L[ℝ] Y) → Prop) (Slot Null Phys : (Y →L[ℝ] q.ker) → Prop),
      (∃ j : V →L[ℝ] Y, Ins j ∧ (∀ v, q (j v) = v) ∧
        ∀ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) →
          Slot π₀ ∧ Null π₀ ∧ Phys π₀) →
      ∃ j : V →L[ℝ] Y, Ins j ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    Slot π₀ ∧ Null π₀ ∧ Phys π₀ ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro DX DY DV DZ _ _ _ _ _ _ _ _ X Y V Z _ _ _ _ W
    B P₁ J L pairs hp hL hB hsym χ hχ i E G₁ Ω hΩ hlocal T b s hs F
    q Λ Tcorr hqB hFred hidx hcorr hrange f hf E₀ d hd Ins Slot Null Phys hsection
  exact insert_rows_in_chart ↥X ↥Y ↥V W
    B P₁ J L pairs hp hL hB hsym χ hχ G₁ Ω hΩ hlocal T b s hs
    q Λ Tcorr hqB hFred hidx hcorr hrange f hf E₀ d hd Ins Slot Null Phys hsection

private theorem native_domains_complete :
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
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    CompleteSpace ↥(originalNativeSobolevSubmodule S 1 m) ∧
    CompleteSpace ↥Y ∧
    CompleteSpace ↥(originalNativeSobolevSubmodule S 0 (m-1)) ∧
    CompleteSpace ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) := by
  intro K disk ν omega S _hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace S.measure m)) := by
    rw [hY]
    exact isClosed_closure
  exact ⟨Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m),
    hclosed.completeSpace_coe,
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (m-1)),
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (S.order + 1))⟩

set_option maxHeartbeats 1300000 in
theorem the_actual_second_slot_keeps_the_repaired_slice_and_every_finite_direction :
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
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let X := originalNativeSobolevSubmodule S 1 m;
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
  ∀ (B : X →L[ℝ] X →L[ℝ] Y) (P₁ J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J z), B a (P₁ z))) →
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
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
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
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY V H Aall targetFrame hinj hread X W
    B P₁ J L pairs hp hL hB hsym χ hχ i E G₁ Ω hΩ hlocal T b s hs F
    q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ d hd
  let Z := originalNativeSobolevSubmodule S 0 (S.order + 1)
  have hcomplete := native_domains_complete S hGeom Y hY
  have cx : CompleteSpace ↥X := hcomplete.1
  have cy : CompleteSpace ↥Y := hcomplete.2.1
  have cv : CompleteSpace ↥V := hcomplete.2.2.1
  have cz : CompleteSpace ↥Z := hcomplete.2.2.2
  have hsection :=
    actual_projection S hGeom Y hY Aall targetFrame hinj hread q hq
  let Ins := fun j : V →L[ℝ] Y => ∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)
  let Slot := fun π₀ : Y →L[ℝ] q.ker =>
    ∀ y : Y, (π₀ y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)
  let Null := fun π₀ : Y →L[ℝ] q.ker =>
    ∀ y : Y, π₀ y = 0 ↔ (WithLp.ofLp y.val).2 0 = 0
  let Phys := fun π₀ : Y →L[ℝ] q.ker =>
    ∀ y : Y, π₀ y = 0 ↔ ∀ᵐ p ∂S.measure, (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0
  have hspaces := @submodule_chart
    (ASDDomains.JetSpace S.measure 1 m) (ASDLinearization.TargetSpace S.measure m)
    (ASDDomains.JetSpace S.measure 0 (m-1)) (ASDDomains.JetSpace S.measure 0 (S.order + 1))
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    X Y V Z cx cy cv cz
  exact hspaces B P₁ J L pairs hp hL hB hsym χ hχ G₁ Ω hΩ hlocal T b s hs
    q Λ Tcorr hqB hFred hidx hcorr hrange f hf E₀ d hd Ins Slot Null Phys hsection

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
    let m := S.order;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let X := originalNativeSobolevSubmodule S 1 m;
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
  ∀ (B : X →L[ℝ] X →L[ℝ] Y) (P₁ J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J z), B a (P₁ z))) →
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
      ∃ j : V →L[ℝ] Y,
      (∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)) ∧
      (∀ v : V, q (j v) = v) ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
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
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := the_actual_second_slot_keeps_the_repaired_slice_and_every_finite_direction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection
