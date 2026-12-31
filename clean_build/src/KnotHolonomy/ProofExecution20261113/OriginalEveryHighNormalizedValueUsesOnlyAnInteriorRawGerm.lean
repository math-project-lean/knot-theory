import KnotHolonomy.ProofExecution20261113.OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open Function Bundle Manifold OriginalASDEndHigherGraphAndPhysicalDecay
open scoped Manifold BigOperators InnerProductSpace EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedValueUsesOnlyAnInteriorRawGerm

universe u

private theorem interior_slab (a B : ℕ) (t : ℝ)
    (hl : (a : ℝ) + 1 < t) (hu : t < (B : ℝ) - 3) (hB : (a : ℝ) + 6 ≤ B) :
    ∃ ℓ : ℕ, a + 2 ≤ ℓ ∧ (ℓ : ℝ) + 4 ≤ B ∧ (ℓ : ℝ) - 1 < t ∧ t < (ℓ : ℝ) + 2 := by
  have ht : 0 ≤ t := by linarith only [hl, Nat.cast_nonneg (α := ℝ) a]
  have hf := Nat.floor_le ht
  have hu' : (⌊t⌋₊ : ℝ) + 3 < B := by linarith only [hf, hu]
  have hnat : ⌊t⌋₊ + 3 < B := by exact_mod_cast hu'
  have ha : a + 6 ≤ B := by exact_mod_cast hB
  let ℓ := max (a + 2) ⌊t⌋₊
  have htop : ℓ + 4 ≤ B := by
    dsimp only [ℓ]
    omega
  refine ⟨ℓ, le_max_left _ _, by exact_mod_cast htop, ?_, ?_⟩
  · rcases le_total (a + 2) ⌊t⌋₊ with h | h
    · rw [show ℓ = ⌊t⌋₊ from max_eq_right h]
      linarith only [hf]
    · rw [show ℓ = a + 2 from max_eq_left h, Nat.cast_add, Nat.cast_ofNat]
      linarith only [hl]
  · have hle : (⌊t⌋₊ : ℝ) ≤ ℓ := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [hle, Nat.lt_floor_add_one t]

theorem every_high_normalized_value_uses_only_an_interior_raw_germ :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    S.GeometryConditions →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → ℕ → P → Quaternion ℝ)
      (N Φ : ℕ → ℕ) (T : V → ℝ),
    (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) → StrictMono Φ →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q₀ := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let b := fun j => (N (Φ j) : ℝ)
    let q := fun j => q₀ (Φ j)
    ContDiffOn ℝ ∞ T O → (∀ z ∈ O, ∀ p F, Rel z p F → T z = h p) →
    (∀ y ∈ O, (aBase : ℝ) + 1 < T y) →
    (∀ j, ContDiff ℝ ∞ (q j)) →
    let H := fun e j p => (1 - q j (h p)) • w e j p + q j (h p) • (1 : Quaternion ℝ)
    let Y := fun e j p => ‖H e j p‖⁻¹ • H e j p
    (∀ j e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p → 5 / 32 ≤ ‖H e j p‖ ^ 2) →
    let Good := fun (u : Bool → P → Quaternion ℝ) (z : V) (Z : Matrix2) =>
      ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s, ASDReference.endCoefficient E e p (F.symm (op Z (F s))) =
            op (ρ₀ (u e p)) (ASDReference.endCoefficient E e p s)
    (∀ y ∈ O, ∀ j, T y < b j - 3 →
      ∀ ℓ : ℕ, aBase + 2 ≤ ℓ → (ℓ : ℝ) + 4 ≤ b j →
      (ℓ : ℝ) - 1 < T y → T y < (ℓ : ℝ) + 2 →
      ∃ D : Set V, IsOpen D ∧ y ∈ D ∧ D ⊆ O ∧
      ∃ R : V → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => R)) ∧
        ∀ z ∈ D, (ℓ : ℝ) - 1 < T z → T z < (ℓ : ℝ) + 2 → Good (fun e => w e j) z (R z)) →
    ∀ j, ∃ Z : V → Matrix2, (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z)) ∧
      (∀ z ∈ O, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ z ∈ O, Good (fun e => Y e j) z (Z z) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U hg ρ₀ hρ ψ₀ hψ O ho hb Rel hae aBase w N Φ T hΦ hN hmono
    L j₀ θcut q₀ b q hT ht hhigh hq H Y hsafe Good hgerm
  have hbase (j : ℕ) : (aBase : ℝ) + 6 ≤ b j := by
    have h₁ := hΦ j
    have h₂ := hN (Φ j)
    have h₃ : aBase + 6 ≤ N (Φ j) := by omega
    dsimp only [b]
    exact_mod_cast h₃
  have hrises (t : ℝ) : ∃ j, t < (N (Φ j) : ℝ) - 3 := by
    obtain ⟨j,hj⟩ := exists_nat_gt (t+3)
    have hh : j ≤ N (Φ j) := by
      have h₁ : j ≤ Φ j := hmono.id_le j
      have h₂ : Φ j ≤ N (Φ j) :=
        ((Nat.le_add_right (Φ j) (Φ j + 1)).trans
          (Nat.le_add_right _ 12)).trans
          ((Nat.le_add_right _ ((Φ j + 1)^6)).trans (hN (Φ j)))
      exact h₁.trans h₂
    have hhr : (j : ℝ) ≤ (N (Φ j) : ℝ) := by exact_mod_cast hh
    exact ⟨j,by linarith only [hj,hhr]⟩
  have hright (n : ℕ) (y : ℝ) (hy : (N n : ℝ) - 13 / 4 ≤ y) :
      q₀ n y = 1 := by
    have hn : j₀ n + L n + 3 = N n := by
      have h₁ := hN n
      dsimp only [j₀,L]
      omega
    have hn' : (j₀ n : ℝ) + (L n : ℝ) + 3 = N n := by exact_mod_cast hn
    have hall : (∑ i ∈ Finset.range (L n), θcut (y - ((j₀ n : ℝ) + (i : ℝ)) + 3)) =
        ∑ _i ∈ Finset.range (L n), (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ (L n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      apply tailCutoff_one
      linarith only [hn',hi',hy]
    have hpos : 0 < (L n : ℝ) := by dsimp only [L]; positivity
    dsimp only [q₀]
    rw [hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self hpos.ne']
  have localRamp (j : ℕ) (y : V) (hy : y ∈ O) :
      ∃ D : Set V, IsOpen D ∧ y ∈ D ∧ D ⊆ O ∧
        ∃ Z : V → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
          (∀ z ∈ D, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ z ∈ D, Good (fun e => Y e j) z (Z z) := by
    have useInterior :
        ∃ k : ℕ, T y < b k - 3 ∧
          ∃ (J : Set ℝ) (Q : ℝ → ℝ), IsOpen J ∧ T y ∈ J ∧ ContDiff ℝ ∞ Q ∧
            (∀ e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
              5 / 32 ≤ ‖(1 - Q (h p)) • w e k p + Q (h p) • (1 : Quaternion ℝ)‖ ^ 2) ∧
            ∀ e p, h p ∈ J →
              (1 - Q (h p)) • w e k p + Q (h p) • (1 : Quaternion ℝ) = H e j p := by
      by_cases hinterior : T y < b j - 3
      · exact ⟨j, hinterior, univ, q j, isOpen_univ, mem_univ _, hq j, hsafe j, fun _ _ _ => rfl⟩
      · obtain ⟨k,hk⟩ := hrises (T y)
        refine ⟨k, hk, Ioi (b j - 13 / 4), fun _ => 1, isOpen_Ioi,
          show b j - 13 / 4 < T y by linarith only [hinterior], contDiff_const, ?_, ?_⟩
        · intro e p _ _
          norm_num
        · intro e p hp
          have hq1 := hright (Φ j) _ (le_of_lt (mem_Ioi.mp hp))
          simp only [H, q, hq1, sub_self, zero_smul, one_smul, zero_add]
    obtain ⟨k,hk,J,Q,hJ,hyJ,hQ,hQb,heq⟩ := useInterior
    obtain ⟨ℓ,hl,hbℓ,hlow,hup⟩ := interior_slab aBase (N (Φ k)) (T y)
      (hhigh y hy) hk (hbase k)
    obtain ⟨D₀,hD₀,hy₀,hsub,R,hR,hr⟩ := hgerm y hy k hk ℓ hl hbℓ hlow hup
    let D := D₀ ∩ T ⁻¹' (J ∩ Ioo ((ℓ : ℝ) - 1) ((ℓ : ℝ) + 2))
    have hD : IsOpen D :=
      (hT.continuousOn.mono hsub).isOpen_inter_preimage hD₀ (hJ.inter isOpen_Ioo)
    have hDO : D ⊆ O := inter_subset_left.trans hsub
    obtain ⟨Z,hZ,hU,hread⟩ :=
      OriginalEveryCompatibleEndCoefficientSeesThatSameStrongRamp.every_compatible_end_coefficient_sees_that_same_strong_ramp
        S hg ρ₀ hρ ψ₀ hψ D hD (hDO.trans hb) R (Q ∘ T)
        (hQ.comp_contDiffOn (hT.mono hDO)) (fun z hz => hR z hz.1)
        Rel (ae_restrict_of_ae_restrict_of_subset hDO hae) aBase
        (fun e => w e k) (fun _ p => Q (h p)) (by
          intro z hz p F hf
          obtain ⟨e,hu,hh,hs⟩ := hr z hz.1 hz.2.2.1 hz.2.2.2 p F hf
          exact ⟨e,hu,hh,congrArg Q (ht z (hDO hz) p F hf),hs⟩) hQb
    refine ⟨D,hD,⟨hy₀,hyJ,hlow,hup⟩,hDO,Z,hZ,hU,?_⟩
    intro z hz p F hf
    obtain ⟨e,hu,hh,hs⟩ := hread z hz p F hf
    have hpJ : h p ∈ J := (ht z (hDO hz) p F hf) ▸ (show T z ∈ J from hz.2.1)
    refine ⟨e,hu,hh,fun s => ?_⟩
    exact (hs s).trans (congrArg
      (fun v : Quaternion ℝ => op (ρ₀ (‖v‖⁻¹ • v)) (ASDReference.endCoefficient E e p s))
      (heq e p hpJ))
  intro j
  obtain ⟨Z,hZ,hr,heq⟩ :=
    OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis.pointwise_linear_germs_glue_on_every_physical_window_including_its_axis
      S hg ρ₀ O ho hb Rel hae aBase Y (by
        intro k y hy
        obtain ⟨D,hD,hDy,hDO,R,hR,_,hr⟩ := localRamp k y hy
        exact ⟨D,hD,hDy,hDO,R,hR,hr⟩) j
  refine ⟨Z,hZ,?_,hr⟩
  intro z hz
  obtain ⟨D,hD,hDz,hDO,R,hR,hU,hread⟩ := localRamp j z hz
  rw [heq D hD hDO R hR hread hDz]
  exact hU z hDz

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    S.GeometryConditions →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → ℕ → P → Quaternion ℝ)
      (N Φ : ℕ → ℕ) (T : V → ℝ),
    (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) → StrictMono Φ →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q₀ := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let b := fun j => (N (Φ j) : ℝ)
    let q := fun j => q₀ (Φ j)
    ContDiffOn ℝ ∞ T O → (∀ z ∈ O, ∀ p F, Rel z p F → T z = h p) →
    (∀ y ∈ O, (aBase : ℝ) + 1 < T y) →
    (∀ j, ContDiff ℝ ∞ (q j)) →
    let H := fun e j p => (1 - q j (h p)) • w e j p + q j (h p) • (1 : Quaternion ℝ)
    let Y := fun e j p => ‖H e j p‖⁻¹ • H e j p
    (∀ j e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p → 5 / 32 ≤ ‖H e j p‖ ^ 2) →
    let Good := fun (u : Bool → P → Quaternion ℝ) (z : V) (Z : Matrix2) =>
      ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s, ASDReference.endCoefficient E e p (F.symm (op Z (F s))) =
            op (ρ₀ (u e p)) (ASDReference.endCoefficient E e p s)
    (∀ y ∈ O, ∀ j, T y < b j - 3 →
      ∀ ℓ : ℕ, aBase + 2 ≤ ℓ → (ℓ : ℝ) + 4 ≤ b j →
      (ℓ : ℝ) - 1 < T y → T y < (ℓ : ℝ) + 2 →
      ∃ D : Set V, IsOpen D ∧ y ∈ D ∧ D ⊆ O ∧
      ∃ R : V → Matrix2, (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => R)) ∧
        ∀ z ∈ D, (ℓ : ℝ) - 1 < T z → T z < (ℓ : ℝ) + 2 → Good (fun e => w e j) z (R z)) →
    ∀ j, ∃ Z : V → Matrix2, (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z)) ∧
      (∀ z ∈ O, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ z ∈ O, Good (fun e => Y e j) z (Z z) := every_high_normalized_value_uses_only_an_interior_raw_germ.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedValueUsesOnlyAnInteriorRawGerm
