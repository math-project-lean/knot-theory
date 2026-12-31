import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

noncomputable section
open Set Function Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceIncludesItsActualSpatialRows

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

def ExpectedWholeB2561 : Prop :=
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
  ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P)
    (tame : ℕ → ℕ → ℝ),
    (∀ k i, 0 ≤ tame k i) →
    (∀ i, IntrinsicGeneratorBasicGoal (P.generator i)) →
    (∀ A : SmoothConnection K, ∃ k : ℕ,
      ∀ i, |intrinsicValue (P.generator i) A| ≤ tame k i) →
    (∀ (m : ℕ) (A : SmoothConnection K) (B : Fin m → SmoothConnection K) (j : ℕ), ∃ k : ℕ,
      ∀ (i : ℕ) (x : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
          intrinsicValue (P.generator i) (affineConnection A B y)) x‖ ≤ tame k i) →
    ∀ (O : ℕ → Set E₃) (ψ : ℕ → E₃ → Complement K)
      (A : ℕ → SmoothConnection K) (D : ℕ → ℕ → Set E₃),
      (∀ c, IsOpen (O c)) →
      (∀ c, ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ (ψ c) (O c)) →
      (∀ c n, IsCompact (D c n) ∧ D c n ⊆ O c) →
      (∀ (c : ℕ) (C : Set E₃), IsCompact C → C ⊆ O c → ∃ n : ℕ, C ⊆ D c n) →
      let atom (c : ℕ) (s : Fin 3) (i : ℕ) (x : E₃) :=
        (V.gradient (lp.single 1 i (P.weight i)) (A c)).val (ψ c x)
          (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s);
      ∃ (Q : WeightedFamily K) (M : ℕ → ℕ → ℕ → ℕ → ℝ),
        Q.generator = P.generator ∧
        SeriesAnalyticGoal Q ∧
        (∀ i, P.weight i ≤ Q.weight i) ∧
        (∀ k i : ℕ, k ≤ i → tame k i / Q.weight i ≤ (1 / 2 : ℝ) ^ i) ∧
        (∀ (pi : Perturbation) (k : ℕ),
          Summable fun i => |coefficient Q pi i| * tame k i) ∧
        (∀ (pi : Perturbation) (k N : ℕ), k ≤ N →
          (∑' i : ℕ, |coefficient Q pi (i + N)| * tame k (i + N)) ≤
            (1 / 2 : ℝ) ^ N * ‖pi‖) ∧
        (∀ i : ℕ,
          let p : Perturbation := lp.single 1 i (Q.weight i);
          (∀ j : ℕ, coefficient Q p j = if j = i then 1 else 0) ∧
          ∀ A : SmoothConnection K, seriesValue Q p A = intrinsicValue (P.generator i) A) ∧
        ((∀ (G : IntrinsicGenerator K) (m : ℕ)
          (A : SmoothConnection K) (B : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ)),
          IsCompact S → ∀ (j : ℕ) (epsilon : ℝ), 0 < epsilon → ∃ i : ℕ,
            ∀ x ∈ S, ∀ k : ℕ, k ≤ j →
              ‖iteratedFDeriv ℝ k (fun y : Fin m → ℝ =>
                intrinsicValue (P.generator i) (affineConnection A B y) -
                  intrinsicValue G (affineConnection A B y)) x‖ < epsilon) →
          CylinderDensityGoal Q) ∧
        (∀ c n j i, 0 ≤ M c n j i) ∧
        (∀ c n j i (s : Fin 3) x, x ∈ D c n →
          ‖iteratedFDerivWithin ℝ j (atom c s i) (O c) x‖ ≤ M c n j i) ∧
        (∀ c n j i : ℕ, Encodable.encode (c,n,j) ≤ i →
          M c n j i / Q.weight i ≤ (1 / 2 : ℝ) ^ i) ∧
        (∀ (pi : Perturbation) c n j,
          Summable fun i => |coefficient Q pi i| * M c n j i) ∧
        (∀ (pi : Perturbation) (c n j N : ℕ), Encodable.encode (c,n,j) ≤ N →
          (∑' i : ℕ, |coefficient Q pi (i + N)| * M c n j (i + N)) ≤
            (1 / 2 : ℝ) ^ N * ‖pi‖) ∧
        (∀ (c : ℕ) (C : Set E₃), IsCompact C → C ⊆ O c → ∀ j : ℕ,
          ∃ (N₀ : ℕ) (B : ℕ → ℝ), (∀ i, 0 ≤ B i) ∧
            (∀ i (s : Fin 3) x, x ∈ C →
              ‖iteratedFDerivWithin ℝ j (atom c s i) (O c) x‖ ≤ B i) ∧
            (∀ pi : Perturbation, Summable fun i => |coefficient Q pi i| * B i) ∧
            ∀ (pi : Perturbation) (N : ℕ), N₀ ≤ N →
              (∑' i : ℕ, |coefficient Q pi (i + N)| * B (i + N)) ≤
                (1 / 2 : ℝ) ^ N * ‖pi‖)

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

set_option maxHeartbeats 600000 in
private theorem smooth_actual_frame_row
    (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0)
    (G : SmoothConnection K) {O : Set E₃} {ψ : E₃ → Complement K}
    (hψ : ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ ψ O) (s : Fin 3) :
    ContDiffOn ℝ ∞
      (fun x => G.val (ψ x) (patchedConeFrame K (ν : ℝ) 1 (ψ x) s)) O := by
  exact ((G.property.2.comp (patchedConeFrame_contMDiff K hν 1 s)).comp_contMDiffOn hψ).contDiffOn

set_option maxHeartbeats 600000 in
private theorem compact_frame_norm_majorant {O D : Set E₃}
    (hOpen : IsOpen O) (hCompact : IsCompact D) (hSub : D ⊆ O)
    (row : Fin 3 → E₃ → Mat₂) (hSmooth : ∀ s, ContDiffOn ℝ ∞ (row s) O) (j : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (s : Fin 3) x, x ∈ D →
      ‖iteratedFDerivWithin ℝ j (row s) O x‖ ≤ b := by
  let S (x : E₃) := ∑ s : Fin 3, ‖iteratedFDerivWithin ℝ j (row s) O x‖
  have hS : ContinuousOn S O :=
    continuousOn_finsetSum _ fun s _ =>
      ((hSmooth s).continuousOn_iteratedFDerivWithin (by simp) hOpen.uniqueDiffOn).norm
  obtain ⟨b, hb⟩ := hCompact.bddAbove_image (hS.mono hSub)
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro s x hx
  have hOne : ‖iteratedFDerivWithin ℝ j (row s) O x‖ ≤ S x :=
    Finset.single_le_sum (f := fun t : Fin 3 => ‖iteratedFDerivWithin ℝ j (row t) O x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
  have hB : S x ≤ b := hb ⟨x, hx, rfl⟩
  exact hOne.trans (hB.trans (le_max_left _ _))
/-- At the initial weight choice, place every original smooth compact spatial row together
with the same tame analytic row and the original weight. -/
theorem the_same_boundary_holonomy_choice_includes_its_actual_spatial_rows :
    ExpectedWholeB2561 := by
  classical
  unfold ExpectedWholeB2561
  intro K ν hν P V tame hTame hBasic hValue hJet O ψ A D hOpen hReader hCompact hCofinal atom
  have hMajorants (c n j i : ℕ) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ (s : Fin 3) x, x ∈ D c n →
        ‖iteratedFDerivWithin ℝ j (atom c s i) (O c) x‖ ≤ b :=
    compact_frame_norm_majorant (hOpen c) (hCompact c n).1 (hCompact c n).2
      (fun s => atom c s i)
      (fun s => smooth_actual_frame_row K ν hν.ne' (V.gradient (lp.single 1 i (P.weight i)) (A c))
        (hReader c) s) j
  choose M hM0 hM using hMajorants
  let spatial (k i : ℕ) : ℝ :=
    match Encodable.decode (α := ℕ × ℕ × ℕ) k with
    | none => 0
    | some (c,n,j) => M c n j i
  have hSpatial0 (k i : ℕ) : 0 ≤ spatial k i := by
    unfold spatial
    split
    · exact le_rfl
    · exact hM0 _ _ _ _
  let combined (k i : ℕ) : ℝ := tame k i + P.weight i + spatial k i
  have hWeightRow (k i : ℕ) : P.weight i ≤ combined k i :=
    (le_add_of_nonneg_left (hTame k i)).trans (le_add_of_nonneg_right (hSpatial0 k i))
  have hTameRow (k i : ℕ) : tame k i ≤ combined k i :=
    (le_add_of_nonneg_right (P.weight_pos i).le).trans (le_add_of_nonneg_right (hSpatial0 k i))
  have hSpatialRow (c n j i : ℕ) : M c n j i ≤ combined (Encodable.encode (c,n,j)) i := by
    have hEq : spatial (Encodable.encode (c,n,j)) i = M c n j i := by
      simp only [spatial, Encodable.encodek]
    change M c n j i ≤ tame (Encodable.encode (c,n,j)) i +
      P.weight i + spatial (Encodable.encode (c,n,j)) i
    rw [hEq]
    exact le_add_of_nonneg_left (add_nonneg (hTame _ i) (P.weight_pos i).le)
  have hValue' (A : SmoothConnection K) : ∃ k : ℕ,
      ∀ i, |intrinsicValue (P.generator i) A| ≤ combined k i := by
    obtain ⟨k, hk⟩ := hValue A
    exact ⟨k, fun i => (hk i).trans (hTameRow k i)⟩
  have hJet' (m : ℕ) (A : SmoothConnection K) (B : Fin m → SmoothConnection K) (j : ℕ) :
      ∃ k : ℕ, ∀ (i : ℕ) (x : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
          intrinsicValue (P.generator i) (affineConnection A B y)) x‖ ≤ combined k i := by
    obtain ⟨k, hk⟩ := hJet m A B j
    exact ⟨k, fun i x => (hk i x).trans (hTameRow k i)⟩
  obtain ⟨Q, hGenerator, hAnalytic, hRatio, hRow, hTail, hSingleton, hDensity⟩ :=
    OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor.the_original_boundary_holonomy_family_has_its_actual_first_tame_divisor
      K P.generator combined (fun k i => (P.weight_pos i).le.trans (hWeightRow k i))
      hBasic hValue' hJet'
  have hDominates (i : ℕ) : P.weight i ≤ Q.weight i := by
    have hHalf : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hDiv := (div_le_div_of_nonneg_right (hWeightRow 0 i) (Q.weight_pos i).le).trans
      ((hRatio 0 i (Nat.zero_le i)).trans hHalf)
    simpa only [one_mul] using (div_le_iff₀ (Q.weight_pos i)).1 hDiv
  have hRestrictedRatio (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f i ≤ combined k i)
      (i : ℕ) (hi : k ≤ i) : f i / Q.weight i ≤ (1 / 2 : ℝ) ^ i :=
    (div_le_div_of_nonneg_right (hf i) (Q.weight_pos i).le).trans (hRatio k i hi)
  have hRestrictedSum (k : ℕ) (f : ℕ → ℝ)
      (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ combined k i) (pi : Perturbation) :
      Summable (fun i => |coefficient Q pi i| * f i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hf0 i))
      (fun i => mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)) (hRow pi k)
  have hRestrictedTail (k : ℕ) (f : ℕ → ℝ)
      (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ combined k i)
      (pi : Perturbation) (N : ℕ) (hN : k ≤ N) :
      (∑' i : ℕ, |coefficient Q pi (i + N)| * f (i + N)) ≤ (1 / 2 : ℝ) ^ N * ‖pi‖ := by
    have hSmall := (summable_nat_add_iff N).2 (hRestrictedSum k f hf0 hf pi)
    have hBig := (summable_nat_add_iff N).2 (hRow pi k)
    exact (hSmall.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hf (i + N))
      (abs_nonneg _)) hBig).trans (hTail pi k N hN)
  have hSpatialSum (pi : Perturbation) (c n j : ℕ) :
      Summable fun i => |coefficient Q pi i| * M c n j i :=
    hRestrictedSum (Encodable.encode (c,n,j)) (M c n j) (hM0 c n j) (hSpatialRow c n j) pi
  have hSpatialTail (pi : Perturbation) (c n j N : ℕ) (hN : Encodable.encode (c,n,j) ≤ N) :
      (∑' i : ℕ, |coefficient Q pi (i + N)| * M c n j (i + N)) ≤ (1 / 2 : ℝ) ^ N * ‖pi‖ :=
    hRestrictedTail (Encodable.encode (c,n,j)) (M c n j) (hM0 c n j) (hSpatialRow c n j) pi N hN
  refine ⟨Q, M, hGenerator, hAnalytic, hDominates,
    fun k => hRestrictedRatio k (tame k) (hTameRow k),
    fun pi k => hRestrictedSum k (tame k) (hTame k) (hTameRow k) pi,
    fun pi k => hRestrictedTail k (tame k) (hTame k) (hTameRow k) pi,
    hSingleton, hDensity, hM0, hM, fun c n j =>
      hRestrictedRatio (Encodable.encode (c,n,j)) (M c n j) (hSpatialRow c n j),
    hSpatialSum, hSpatialTail, ?_⟩
  intro c C hC hCO j
  obtain ⟨n, hn⟩ := hCofinal c C hC hCO
  exact ⟨Encodable.encode (c,n,j), M c n j, hM0 c n j,
    fun i s x hx => hM c n j i s x (hn hx),
    fun pi => hSpatialSum pi c n j, fun pi N => hSpatialTail pi c n j N⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceIncludesItsActualSpatialRows
