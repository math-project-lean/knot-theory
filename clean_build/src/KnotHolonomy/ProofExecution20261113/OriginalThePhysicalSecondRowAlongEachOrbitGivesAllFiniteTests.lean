import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSecondRowAlongEachOrbitGivesAllFiniteTests

universe u

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

private theorem projected_curve_derivative
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y} {x v : X} {A : X →L[ℝ] Y} (π₀ : Y →L[ℝ] Z)
    (hA : HasFDerivAt F A x) (c : ℝ → X)
    (hx : c 0 = x) (hc : HasDerivAt c v 0)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), π₀ (F (c t)) = 0) :
    π₀ (A v) = 0 := by
  have hAt : HasFDerivAt F A (c 0) := hx.symm ▸ hA
  have hcomp : HasDerivAt (fun t => F (c t)) (A v) 0 :=
    hAt.comp_hasDerivAt 0 hc
  have hproj : HasDerivAt (fun t => π₀ (F (c t))) (π₀ (A v)) 0 :=
    π₀.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hconst : HasDerivAt (fun t => π₀ (F (c t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq hz
  exact hproj.unique hconst

private theorem replace_orbit_test :
  ∀ (DX DY DV DZ : Type)
    [NormedAddCommGroup DX] [InnerProductSpace ℝ DX]
    [NormedAddCommGroup DY] [InnerProductSpace ℝ DY]
    [NormedAddCommGroup DV] [InnerProductSpace ℝ DV]
    [NormedAddCommGroup DZ] [NormedSpace ℝ DZ]
    (X : Submodule ℝ DX) (Y : Submodule ℝ DY) (V : Submodule ℝ DV) (Z : Submodule ℝ DZ),
  let W := ↥Z × ℝ
  ∀ (B : X →L[ℝ] X →L[ℝ] Y) (T : X →L[ℝ] Y) (F : X → Y) (Ω : Set X), IsOpen Ω →
  ∀ (q : Y →L[ℝ] V) (d : W →L[ℝ] X) (Ins : (V →L[ℝ] Y) → Prop)
    (Slot Phys : (Y →L[ℝ] q.ker) → Prop) (row : Y → Prop),
    (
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
                    Slot π₀ ∧
                    (∀ y : Y, π₀ y = 0 ↔ row y) ∧
                    Phys π₀ ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i))))) →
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
                    Slot π₀ ∧
                    (∀ y : Y, π₀ y = 0 ↔ row y) ∧
                    Phys π₀ ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ u : W × ℝ, ∃ c : ℝ → X,
                        c 0 = x ∧ HasDerivAt c (U u) 0 ∧
                        ∀ᶠ t in 𝓝 (0 : ℝ), row (F (c t))) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro DX DY DV DZ _ _ _ _ _ _ _ _ X Y V Z W B T F Ω hΩ q d Ins Slot Phys row hraw
  refine Exists.elim hraw ?_
  intro j hj
  have hsmooth := hj.2.2.1
  refine ⟨j, hj.1, hj.2.1, hsmooth, ?_⟩
  intro x hx A
  have hpoint := hj.2.2.2 x hx
  have hA : HasFDerivAt F A x :=
    ((hsmooth.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hpoint.1, hpoint.2.1, hpoint.2.2.1, ?_⟩
  intro B₀ j₀
  refine Exists.elim (hpoint.2.2.2 B₀ j₀) ?_
  intro T₀ horbit
  refine Exists.elim horbit ?_
  intro U hmove
  refine ⟨T₀, U, hmove.1, hmove.2.1, ?_⟩
  intro hsmall hu
  refine Exists.elim (hmove.2.2 hsmall hu) ?_
  intro J₀ hfinite
  refine ⟨J₀, hfinite.1, ?_⟩
  refine Exists.elim hfinite.2 ?_
  intro e he
  refine ⟨e, he.1, he.2.1, ?_⟩
  refine Exists.elim he.2.2 ?_
  intro π₀ hπ
  have hrows := hπ.2.2
  have hzero := hrows.2.1
  have hindex := hrows.2.2.2
  refine ⟨π₀, hπ.1, hπ.2.1, hrows.1, hzero, hrows.2.2.1, hindex.1, hindex.2.1, ?_⟩
  intro hcurves
  refine hindex.2.2 ?_
  intro u
  obtain ⟨c, hc, hder, hz⟩ := hcurves u
  exact projected_curve_derivative π₀ hA c hc hder
    (hz.mono fun t ht => (hzero (F (c t))).mpr ht)

set_option maxHeartbeats 900000 in
private theorem actual_orbit_test :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] H)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    let X := originalNativeSobolevSubmodule S 1 m;
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (B : X →L[ℝ] X →L[ℝ] Y) (T : X →L[ℝ] Y) (F : X → Y)
      (Ω : Set X), IsOpen Ω →
    ∀ (q : Y →L[ℝ] V) (d : W →L[ℝ] X),
    (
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
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i))))) →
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
                    ((∀ u : W × ℝ, ∃ c : ℝ → X,
                        c 0 = x ∧ HasDerivAt c (U u) 0 ∧
                        ∀ᶠ t in 𝓝 (0 : ℝ), (WithLp.ofLp (F (c t)).val).2 0 = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y V H Aall targetFrame X W B T F Ω hΩ q d hraw
  let Z := originalNativeSobolevSubmodule S 0 (S.order + 1)
  let Ins := fun j : V →L[ℝ] Y => ∀ v : V, (j v).val = WithLp.toLp 2 (v.val, 0)
  let Slot := fun π₀ : Y →L[ℝ] q.ker =>
    ∀ y : Y, (π₀ y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)
  let Phys := fun π₀ : Y →L[ℝ] q.ker =>
    ∀ y : Y, π₀ y = 0 ↔ ∀ᵐ p ∂S.measure, (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0
  let row := fun y : Y => (WithLp.ofLp y.val).2 0 = 0
  have hspaces := @replace_orbit_test
    (ASDDomains.JetSpace S.measure 1 m) (ASDLinearization.TargetSpace S.measure m)
    (ASDDomains.JetSpace S.measure 0 (m-1)) (ASDDomains.JetSpace S.measure 0 (S.order + 1))
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance X Y V Z
  exact hspaces B T F Ω hΩ q d Ins Slot Phys row hraw

set_option maxHeartbeats 950000 in
theorem the_physical_second_row_along_each_orbit_gives_all_finite_tests :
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
                    ((∀ u : W × ℝ, ∃ c : ℝ → X,
                        c 0 = x ∧ HasDerivAt c (U u) 0 ∧
                        ∀ᶠ t in 𝓝 (0 : ℝ), (WithLp.ofLp (F (c t)).val).2 0 = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro K disk ν omega S hGeom
  exact fun Y hY Aall targetFrame hinj hread B P₁ J L pairs hp hL hB hsym χ hχ
      G₁ Ω hΩ hlocal T b s hs q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ d hd =>
    @actual_orbit_test K disk ν omega S Y Aall targetFrame B T
      (fun z => T z + b • B z z + s z • G₁ z) Ω hΩ q d
      (@OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection.the_actual_second_slot_keeps_the_repaired_slice_and_every_finite_direction
        K disk ν omega S hGeom Y hY Aall targetFrame hinj hread B P₁ J L pairs hp hL hB hsym χ hχ
        G₁ Ω hΩ hlocal T b s hs q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ d hd)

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
                    ((∀ u : W × ℝ, ∃ c : ℝ → X,
                        c 0 = x ∧ HasDerivAt c (U u) 0 ∧
                        ∀ᶠ t in 𝓝 (0 : ℝ), (WithLp.ofLp (F (c t)).val).2 0 = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := the_physical_second_row_along_each_orbit_gives_all_finite_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSecondRowAlongEachOrbitGivesAllFiniteTests
