import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceIncludesItsActualSpatialRows
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryWeightedGradientAtomsHaveTheirActualSpatialSeries

/-!
The original single family choice supplies its actual compact spatial series.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

open Set Filter Function Manifold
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
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceIncludesItsActualSpatialRows
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryWeightedGradientAtomsHaveTheirActualSpatialSeries

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

def ExpectedWholeB2564 : Prop :=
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
                (1 / 2 : ℝ) ^ N * ‖pi‖) ∧
        ∃ (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
          let newAtom (c : ℕ) (s : Fin 3) (i : ℕ) (x : E₃) :=
            (VQ.gradient (lp.single 1 i (Q.weight i)) (A c)).val (ψ c x)
              (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s);
          ‖T‖ ≤ 1 ∧
          (∀ pi i, T pi i = pi i * (P.weight i / Q.weight i)) ∧
          (∀ pi A₀, VQ.gradient pi A₀ = V.gradient (T pi) A₀) ∧
          (∀ i A₀, VQ.gradient (lp.single 1 i (Q.weight i)) A₀ =
            V.gradient (lp.single 1 i (P.weight i)) A₀) ∧
          (∀ c s i x, newAtom c s i x = atom c s i x) ∧
          (∀ c n j i (s : Fin 3) x, x ∈ D c n →
            ‖iteratedFDerivWithin ℝ j (newAtom c s i) (O c) x‖ ≤ M c n j i) ∧
          ∀ (c : ℕ) (s : Fin 3) (pi : Perturbation) (cut : ℕ → Perturbation),
            (∀ m j : ℕ, cut m j = if j < m then pi j else 0) →
            let finite (m : ℕ) (x : E₃) :=
              (VQ.gradient (cut m) (A c)).val (ψ c x)
                (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
            let a := newAtom c s
            let row (x : E₃) := ∑' j : ℕ, coefficient Q pi j • a j x
            (∀ m x, finite m x = ∑ j ∈ Finset.range m, coefficient Q pi j • a j x) ∧
            (∀ m k x, x ∈ O c →
              iteratedFDerivWithin ℝ k (finite m) (O c) x =
                ∑ j ∈ Finset.range m, coefficient Q pi j • iteratedFDerivWithin ℝ k (a j) (O c) x) ∧
            (∀ x, x ∈ O c → Summable (fun j => ‖coefficient Q pi j • a j x‖)) ∧
            (∀ k x, x ∈ O c →
              Summable (fun j => ‖coefficient Q pi j • iteratedFDerivWithin ℝ k (a j) (O c) x‖)) ∧
            ContDiffOn ℝ ∞ row (O c) ∧
            (∀ k x, x ∈ O c →
              iteratedFDerivWithin ℝ k row (O c) x =
                ∑' j : ℕ, coefficient Q pi j • iteratedFDerivWithin ℝ k (a j) (O c) x) ∧
            TendstoLocallyUniformlyOn finite row atTop (O c) ∧
            (∀ k : ℕ, TendstoLocallyUniformlyOn
              (fun m => iteratedFDerivWithin ℝ k (finite m) (O c))
              (iteratedFDerivWithin ℝ k row (O c)) atTop (O c)) ∧
            (∀ (C : Set E₃), C ⊆ O c → ∀ (k : ℕ) (B : ℕ → ℝ),
              (∀ j, 0 ≤ B j) →
              (∀ j x, x ∈ C → ‖iteratedFDerivWithin ℝ k (a j) (O c) x‖ ≤ B j) →
              Summable (fun j => |coefficient Q pi j| * B j) →
              ∀ m x, x ∈ C →
                ‖iteratedFDerivWithin ℝ k (finite m) (O c) x -
                  iteratedFDerivWithin ℝ k row (O c) x‖ ≤
                  ∑' j : ℕ, |coefficient Q pi (j + m)| * B (j + m)) ∧
            (∀ (n k m : ℕ) x, x ∈ D c n →
              ‖iteratedFDerivWithin ℝ k (finite m) (O c) x -
                iteratedFDerivWithin ℝ k row (O c) x‖ ≤
                ∑' j : ℕ, |coefficient Q pi (j + m)| * M c n k (j + m)) ∧
            (∀ (n k m : ℕ), Encodable.encode (c,n,k) ≤ m →
              ∀ x, x ∈ D c n →
                ‖iteratedFDerivWithin ℝ k (finite m) (O c) x -
                  iteratedFDerivWithin ℝ k row (O c) x‖ ≤ (1 / 2 : ℝ) ^ m * ‖pi‖)

/-- The single family chosen with the original catalogue supplies the genuine locally uniform
spatial gradient series on every chart and connection of that catalogue. -/
theorem the_same_boundary_holonomy_choice_supplies_its_actual_spatial_series :
    ExpectedWholeB2564 := by
  intro K ν hν P V tame hTame hBasic hValue hAffine O ψ A D hO hψ hD hCover
  obtain ⟨Q, M, hGen, hAnalytic, hWeight, hTameDecay, hTameSum, hTameTail, hSingleton,
      hDense, hNonneg, hOldBound, hSpatialDecay, hSpatialSum, hSpatialTail, hCompact⟩ :=
    the_same_boundary_holonomy_choice_includes_its_actual_spatial_rows
      K ν hν P V tame hTame hBasic hValue hAffine O ψ A D hO hψ hD hCover
  obtain ⟨T, hT, hCoord, _, _, _, _, _, _, _, VQ, hGradient, _, hAtomGradient, _, _, _⟩ :=
    the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors K ν P Q hGen hWeight V
  let oldAtom (c : ℕ) (s : Fin 3) (i : ℕ) (x : E₃) :=
    (V.gradient (lp.single 1 i (P.weight i)) (A c)).val (ψ c x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
  let newAtom (c : ℕ) (s : Fin 3) (i : ℕ) (x : E₃) :=
    (VQ.gradient (lp.single 1 i (Q.weight i)) (A c)).val (ψ c x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
  have hSame (c : ℕ) (s : Fin 3) (i : ℕ) : newAtom c s i = oldAtom c s i := by
    funext x
    change (VQ.gradient (lp.single 1 i (Q.weight i)) (A c)).val (ψ c x)
          (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s) =
      (V.gradient (lp.single 1 i (P.weight i)) (A c)).val (ψ c x)
        (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
    rw [hAtomGradient i (A c)]
  have hNewBound (c n j i : ℕ) (s : Fin 3) (x : E₃) (hx : x ∈ D c n) :
      ‖iteratedFDerivWithin ℝ j (newAtom c s i) (O c) x‖ ≤ M c n j i := by
    rw [hSame c s i]
    exact hOldBound c n j i s x hx
  refine ⟨Q, M, hGen, hAnalytic, hWeight, hTameDecay, hTameSum, hTameTail, hSingleton,
    hDense, hNonneg, hOldBound, hSpatialDecay, hSpatialSum, hSpatialTail, hCompact,
    T, VQ, hT, hCoord, hGradient, hAtomGradient, ?_, hNewBound, ?_⟩
  · intro c s i x
    exact congrFun (hSame c s i) x
  · intro c s pi cut hCut
    let finite (m : ℕ) (x : E₃) :=
      (VQ.gradient (cut m) (A c)).val (ψ c x) (patchedConeFrame K (ν : ℝ) 1 (ψ c x) s)
    let row (x : E₃) := ∑' i : ℕ, coefficient Q pi i • newAtom c s i x
    have hMajorants (C : Set E₃) (hC : IsCompact C) (hSub : C ⊆ O c) (k : ℕ) :
        ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
          (∀ i x, x ∈ C → ‖iteratedFDerivWithin ℝ k (newAtom c s i) (O c) x‖ ≤ B i) ∧
          Summable (fun i => |coefficient Q pi i| * B i) := by
      obtain ⟨_, B, hB, hOld, hSum, _⟩ := hCompact c C hC hSub k
      refine ⟨B, hB, ?_, hSum pi⟩
      intro i x hx
      rw [hSame c s i]
      exact hOld i s x hx
    obtain ⟨hFinite, hFiniteJet, hValueSum, hJetSum, hSmooth, hTermwise, hLocal, hLocalJet, hTail⟩ :=
      the_same_weighted_boundary_gradient_atoms_have_their_actual_spatial_series
        K ν hν Q hAnalytic VQ (A c) pi cut hCut (O c) (hO c) (ψ c) (hψ c) s hMajorants
    have hCatalogueTail (n k m : ℕ) (x : E₃) (hx : x ∈ D c n) :
        ‖iteratedFDerivWithin ℝ k (finite m) (O c) x -
          iteratedFDerivWithin ℝ k row (O c) x‖ ≤
          ∑' i : ℕ, |coefficient Q pi (i + m)| * M c n k (i + m) :=
      hTail (D c n) (hD c n).2 k (M c n k) (hNonneg c n k)
        (fun i y hy => hNewBound c n k i s y hy) (hSpatialSum pi c n k) m x hx
    exact ⟨hFinite, hFiniteJet, hValueSum, hJetSum, hSmooth, hTermwise, hLocal, hLocalJet, hTail,
      hCatalogueTail, fun n k m hm x hx => (hCatalogueTail n k m x hx).trans
        (hSpatialTail pi c n k m hm)⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyChoiceSuppliesItsActualSpatialSeries

