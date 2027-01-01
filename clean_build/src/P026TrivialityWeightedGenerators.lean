import P026TrivialityNativeRealMetric
import P026TrivialityCutoff
import P026TrivialityBundleProjection

/-! One genuine unitary frame block and a compact-core generating family.
The intrinsic range projection is the same fixed coordinate projection
where the single cutoff equals one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open P026Ordinary
universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M)
  (σ : (q : M) → B.Fiber q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model B.Fiber)))

local instance (q : M) : InnerProductSpace ℝ (B.Fiber q) := nativeRealInner B q

def cutoffFrameColumns (φ : M → ℝ) :
    Fin (Module.finrank ℝ SU2Model) → (q : M) → B.Fiber q :=
  fun j q => φ q • partialUnitaryColumn B σ hσ (stdOrthonormalBasis ℝ SU2Model j) q

theorem cutoffFrameColumns_smooth (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M))
    (j : Fin (Module.finrank ℝ SU2Model)) :
    SmoothOriginalSection (d := 4) SU2Model (cutoffFrameColumns B σ hσ φ j) :=
  cutoffUnitaryColumn_contMDiff B σ hσ (stdOrthonormalBasis ℝ SU2Model j) φ hφ hsupp

omit [T2Space M] [NormalSpace M] [SigmaCompactSpace M] in
theorem cutoffFrameColumns_spans (φ : M → ℝ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M))
    (q : M) (hq : φ q ≠ 0) :
    Submodule.span ℝ (range (fun j => cutoffFrameColumns B σ hσ φ j q)) = ⊤ := by
  have hqU : q ∈ sectionNonzeroOpen B σ hσ := hsupp (subset_closure hq)
  let e : SU2Model ≃ₗᵢ[ℝ] B.Fiber q :=
    { (sectionUnitaryFrame B σ hσ ⟨q, hqU⟩).toLinearEquiv.restrictScalars ℝ with
      norm_map' := fun v => (sectionUnitaryFrame B σ hσ ⟨q, hqU⟩).norm_map v }
  let b := (stdOrthonormalBasis ℝ SU2Model).toBasis.map e.toLinearEquiv
  have hc (j : Fin (Module.finrank ℝ SU2Model)) :
      cutoffFrameColumns B σ hσ φ j q = φ q • b j := by
    change φ q • partialUnitaryColumn B σ hσ (stdOrthonormalBasis ℝ SU2Model j) q = _
    rw [partialUnitaryColumn_on B σ hσ _ (⟨q, hqU⟩ : sectionNonzeroOpen B σ hσ)]
    rfl
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨j, rfl⟩
  have hmem := Submodule.subset_span (R := ℝ)
    (s := range (fun j => cutoffFrameColumns B σ hσ φ j q)) (mem_range_self j)
  have hm := (Submodule.span ℝ (range (fun j => cutoffFrameColumns B σ hσ φ j q))).smul_mem
    ((φ q)⁻¹) hmem
  have he : (φ q)⁻¹ • cutoffFrameColumns B σ hσ φ j q = b j := by
    rw [hc, smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [he] at hm
  exact hm

omit [T2Space M] [NormalSpace M] [SigmaCompactSpace M] in
theorem cutoffFrameColumns_surjective_at_one (φ : M → ℝ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M))
    (q : M) (hq : φ q = 1) :
    Surjective (innerFamilyEmbedding (fun j => cutoffFrameColumns B σ hσ φ j q)) := by
  have hnz : φ q ≠ 0 := by rw [hq]; exact one_ne_zero
  have hqU : q ∈ sectionNonzeroOpen B σ hσ := hsupp (subset_closure hnz)
  let e : SU2Model ≃ₗᵢ[ℝ] B.Fiber q :=
    { (sectionUnitaryFrame B σ hσ ⟨q, hqU⟩).toLinearEquiv.restrictScalars ℝ with
      norm_map' := fun v => (sectionUnitaryFrame B σ hσ ⟨q, hqU⟩).norm_map v }
  let b := (stdOrthonormalBasis ℝ SU2Model).map e
  have he : (fun j => cutoffFrameColumns B σ hσ φ j q) = b := by
    funext j
    change φ q • partialUnitaryColumn B σ hσ (stdOrthonormalBasis ℝ SU2Model j) q = b j
    rw [hq, one_smul,
      partialUnitaryColumn_on B σ hσ _ (⟨q, hqU⟩ : sectionNonzeroOpen B σ hσ)]
    rfl
  rw [he]
  exact innerFamilyEmbedding_basis_surjective b

variable {n : ℕ}

def weightedGenerators (φ : M → ℝ) (S : Fin n → (q : M) → B.Fiber q) :
    Fin (Module.finrank ℝ SU2Model + n) → (q : M) → B.Fiber q :=
  fun i q => augmentFamily (φ q) (fun j => cutoffFrameColumns B σ hσ φ j q)
    (fun j => S j q) i

theorem weightedGenerators_smooth (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M))
    (S : Fin n → (q : M) → B.Fiber q)
    (hS : ∀ j, SmoothOriginalSection (d := 4) SU2Model (S j))
    (i : Fin (Module.finrank ℝ SU2Model + n)) :
    SmoothOriginalSection (d := 4) SU2Model (weightedGenerators B σ hσ φ S i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [SmoothOriginalSection, weightedGenerators, augmentFamily_left] using
      cutoffFrameColumns_smooth B σ hσ φ hφ hsupp j
  · simpa only [SmoothOriginalSection, weightedGenerators, augmentFamily_right, Pi.smul_apply] using!
      ((contMDiff_const (c := (1 : ℝ))).sub hφ).smul_section (hS j)

omit [T2Space M] [NormalSpace M] [SigmaCompactSpace M] in
theorem weightedGenerators_projection_at_one (φ : M → ℝ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M))
    (S : Fin n → (q : M) → B.Fiber q) (q : M) (hq : φ q = 1) :
    originalSectionProjection (weightedGenerators B σ hσ φ S) q =
      fixedFirstBlockProjection (Module.finrank ℝ SU2Model) n := by
  change innerFamilyProjection (augmentFamily (φ q)
    (fun j => cutoffFrameColumns B σ hσ φ j q) (fun j => S j q)) = _
  rw [hq]
  exact augmentedProjection_at_one _ _
    (cutoffFrameColumns_surjective_at_one B σ hσ φ hsupp q hq)

include hσ in
/-- A genuine finite globally generating family of the same bundle, whose
range projection is literally the fixed first-block projection on a closed
set with an internally supplied nonzero section. -/
theorem exists_weighted_global_generators
    (A K : Set M) (hA : IsClosed A) (hK : IsCompact K)
    (hcover : ∀ q : M, q ∈ K ∨ q ∈ A)
    (hσA : ∀ q ∈ A, σ q ≠ 0) :
    ∃ n : ℕ, ∃ S : Fin (Module.finrank ℝ SU2Model + n) → (q : M) → B.Fiber q,
      (∀ i, SmoothOriginalSection (d := 4) SU2Model (S i)) ∧
      (∀ q, Submodule.span ℝ (range (fun i => S i q)) = ⊤) ∧
      ∀ q ∈ A, originalSectionProjection S q =
        fixedFirstBlockProjection (Module.finrank ℝ SU2Model) n := by
  classical
  let U := sectionNonzeroOpen B σ hσ
  have hAU : A ⊆ (U : Set M) := by
    intro q hq
    exact (sectionNonzeroOpen_mem B σ hσ q).2 (hσA q hq)
  obtain ⟨φ, hφ, hφA, hsupp, _⟩ := exists_smooth_cutoff_closed_open (d := 4) A U hA U.isOpen hAU
  obtain ⟨n, S, hS, hspan⟩ := P026NativeRoute2.exists_finite_global_generating_sections
    (d := 4) SU2Model (V := B.Fiber) K hK
  refine ⟨n, weightedGenerators B σ hσ φ S,
    weightedGenerators_smooth B σ hσ φ hφ hsupp S hS, ?_, ?_⟩
  · intro q
    by_cases hq : φ q = 0
    · have hqK : q ∈ K := by
        rcases hcover q with h | h
        · exact h
        · have he := hφA h
          simp only [Pi.one_apply] at he
          exact False.elim (zero_ne_one (hq.symm.trans he))
      exact augmentFamily_spans _ _ _ (hspan q hqK)
        (fun hz => False.elim (hz hq))
    · apply top_unique
      rw [← cutoffFrameColumns_spans B σ hσ φ hsupp q hq]
      apply Submodule.span_mono
      rintro v ⟨j, rfl⟩
      exact ⟨Fin.castAdd n j, by simp [weightedGenerators]⟩
  · intro q hq
    exact weightedGenerators_projection_at_one B σ hσ φ hsupp S q (hφA hq)

#print axioms cutoffFrameColumns_spans
#print axioms weightedGenerators_projection_at_one
#print axioms exists_weighted_global_generators
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
