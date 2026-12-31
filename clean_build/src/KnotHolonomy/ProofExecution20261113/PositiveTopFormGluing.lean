import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Dependent weighted top-form gluing: preliminary source, NOT kernel checked.
Proof bodies are present but have not been elaborated or kernel checked.
The accompanying contract records the verification boundary.
-/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff BigOperators Topology

namespace KnotHolonomy.ProofExecution20261113.PositiveTopFormGluing

universe u v
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
variable {ι : Type v}

/-- The sum is taken in the actual tangent fiber at each point. -/
def weightedForm (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n)) :
    (p : M) → ContinuousAlternatingMap ℝ (TangentSpace (𝓡 n) p) ℝ (Fin n) :=
  fun p => ∑ᶠ i, ρ i p • α i p

theorem weightedForm_full_value
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n)) :
    weightedForm ρ α = (fun p => ∑ᶠ i, ρ i p • α i p) := rfl

/-- Actual partition supply from an open cover, with the same index type. -/
theorem exists_subordinate_partition [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡 n) ∞ M] (U : ι → Set M)
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : univ ⊆ ⋃ i, U i) :
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ, ρ.IsSubordinate U := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  letI : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ U hUopen hUcover

/-- Evaluation reduces the dependent fiber sum to an ordinary finite real sum. -/
theorem weightedForm_apply_finset
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n))
    (p : M) (v : Fin n → TangentSpace (𝓡 n) p) :
    weightedForm ρ α p v = ∑ i ∈ ρ.finsupport p, ρ i p * α i p v := by
  classical
  have h := ρ.sum_finsupport_smul_eq_finsum p (fun i _ => α i p)
  rw [weightedForm, ← h, ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
/-- Every vector positive for one local form remains positive after gluing. -/
theorem weightedForm_positive
    (U : ι → Set M) (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ)
    (hρ : ρ.IsSubordinate U)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n))
    (hoverlap : ∀ i j p, p ∈ U i → p ∈ U j →
      ∃ c : ℝ, 0 < c ∧ α i p = c • α j p)
    (p : M) (i : ι) (hi : p ∈ U i)
    (v : Fin n → TangentSpace (𝓡 n) p) (hv : 0 < α i p v) :
    0 < weightedForm ρ α p v := by
  classical
  have hlocal : ∀ k ∈ ρ.finsupport p, 0 < α k p v := by
    intro k hk
    have hne : ρ k p ≠ 0 := by
      simpa only [ρ.mem_finsupport, Function.mem_support] using hk
    have hkU : p ∈ U k := hρ k (subset_closure hne)
    obtain ⟨c, hc, heq⟩ := hoverlap k i p hkU hi
    rw [heq, ContinuousAlternatingMap.smul_apply]
    exact mul_pos hc hv
  obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (show p ∈ (univ : Set M) from mem_univ p)
  have hjmem : j ∈ ρ.finsupport p := by
    simpa only [ρ.mem_finsupport, Function.mem_support] using ne_of_gt hj
  rw [weightedForm_apply_finset]
  apply Finset.sum_pos'
  · intro k hk
    exact mul_nonneg (ρ.nonneg k p) (le_of_lt (hlocal k hk))
  · exact ⟨j, hjmem, mul_pos hj (hlocal j hjmem)⟩
/-- A positive locally finite combination of proportional nonzero forms is nonzero. -/
theorem weightedForm_nonvanishing
    (U : ι → Set M) (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ)
    (hρ : ρ.IsSubordinate U)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n))
    (hαne : ∀ i p, p ∈ U i → α i p ≠ 0)
    (hoverlap : ∀ i j p, p ∈ U i → p ∈ U j →
      ∃ c : ℝ, 0 < c ∧ α i p = c • α j p) :
    ∀ p, weightedForm ρ α p ≠ 0 := by
  classical
  intro p
  obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (show p ∈ (univ : Set M) from mem_univ p)
  have hjmem : j ∈ ρ.finsupport p := by
    simpa only [ρ.mem_finsupport, Function.mem_support] using ne_of_gt hj
  have hjU : p ∈ U j := hρ j (subset_closure (ne_of_gt hj))
  have hex : ∃ v, α j p v ≠ 0 := by
    by_contra h
    apply hαne j p hjU
    ext v
    simpa using not_exists.mp h v
  obtain ⟨v, hv⟩ := hex
  have hlocal : ∀ k, k ∈ ρ.finsupport p →
      ∃ c : ℝ, 0 < c ∧ α k p = c • α j p := by
    intro k hk
    have hkne : ρ k p ≠ 0 := by
      simpa only [ρ.mem_finsupport, Function.mem_support] using hk
    have hkU : p ∈ U k := hρ k (subset_closure hkne)
    exact hoverlap k j p hkU hjU
  let c : ι → ℝ := fun k => if hk : k ∈ ρ.finsupport p then
      Classical.choose (hlocal k hk) else 0
  have hcpos : ∀ k, k ∈ ρ.finsupport p → 0 < c k := by
    intro k hk
    simpa only [c, dif_pos hk] using (Classical.choose_spec (hlocal k hk)).1
  have hceq : ∀ k, k ∈ ρ.finsupport p → α k p = c k • α j p := by
    intro k hk
    simpa only [c, dif_pos hk] using (Classical.choose_spec (hlocal k hk)).2
  have hsum : 0 < ∑ k ∈ ρ.finsupport p, ρ k p * c k := by
    apply Finset.sum_pos'
    · intro k hk
      exact mul_nonneg (ρ.nonneg k p) (le_of_lt (hcpos k hk))
    · exact ⟨j, hjmem, mul_pos hj (hcpos j hjmem)⟩
  have heval : weightedForm ρ α p v =
      (∑ k ∈ ρ.finsupport p, ρ k p * c k) * α j p v := by
    rw [weightedForm_apply_finset, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hceq k hk, ContinuousAlternatingMap.smul_apply]
    ring
  intro hzero
  have hz : weightedForm ρ α p v = 0 := by rw [hzero]; rfl
  rw [heval] at hz
  exact (mul_ne_zero (ne_of_gt hsum) hv) hz
/-- Chart coefficients of the dependent weighted form, reduced locally to
real-valued finite sums. This proof is intentionally incomplete. -/
theorem weightedForm_coefficients_smooth [IsManifold (𝓡 n) ∞ M]
    (U : ι → Set M) (hUopen : ∀ i, IsOpen (U i))
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ) (hρ : ρ.IsSubordinate U)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n))
    (hαsmooth : ∀ (i : ι) (a : M), ContDiffOn ℝ ∞
      (fun x : Model n => α i ((extChartAt (𝓡 n) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 n) a).target ∩ (extChartAt (𝓡 n) a).symm ⁻¹' U i)) :
    ∀ a : M, ContDiffOn ℝ ∞
      (fun x : Model n => weightedForm ρ α ((extChartAt (𝓡 n) a).symm x)
        (chartFrame a x)) (extChartAt (𝓡 n) a).target := by
  intro a x hx
  have htarget : (extChartAt (𝓡 n) a).target ∈ 𝓝 x :=
    (isOpen_extChartAt_target a).mem_nhds hx
  apply ContDiffAt.contDiffWithinAt
  classical
  let e := extChartAt (𝓡 n) a
  let y : M := e.symm x
  have hcont : ContinuousAt e.symm x := continuousAt_extChartAt_symm'' hx
  obtain ⟨t, ht, hfinite⟩ := ρ.locallyFinite y
  let s : Finset ι := hfinite.toFinset
  have htchart : e.symm ⁻¹' t ∈ 𝓝 x := hcont.preimage_mem_nhds ht
  let g : ι → Model n → ℝ := fun i z =>
    ρ i (e.symm z) * α i (e.symm z) (chartFrame a z)
  have hg : ∀ i, ContDiffAt ℝ ∞ (g i) x := by
    intro i
    by_cases hy : y ∈ tsupport (ρ i)
    · have hyU : y ∈ U i := hρ i hy
      have hUchart : e.symm ⁻¹' U i ∈ 𝓝 x :=
        hcont.preimage_mem_nhds ((hUopen i).mem_nhds hyU)
      have hα : ContDiffAt ℝ ∞
          (fun z : Model n => α i (e.symm z) (chartFrame a z)) x :=
        (hαsmooth i a x ⟨hx, hyU⟩).contDiffAt (inter_mem htarget hUchart)
      have hρsmooth : ContDiffAt ℝ ∞ (fun z : Model n => ρ i (e.symm z)) x := by
        have he : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ e.symm x :=
          (contMDiffOn_extChartAt_symm a x hx).contMDiffAt htarget
        exact (((ρ i).contMDiff.contMDiffAt).comp x he).contDiffAt
      exact hρsmooth.mul hα
    · have hzero : e.symm ⁻¹' (tsupport (ρ i))ᶜ ∈ 𝓝 x :=
        hcont.preimage_mem_nhds ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hy)
      have heq : g i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hzero] with z hz
        have hz0 : ρ i (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [g, hz0]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq
  have hsum : ContDiffAt ℝ ∞ (fun z => ∑ i ∈ s, g i z) x :=
    ContDiffAt.sum (fun i _ => hg i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [htchart] with z hz
  have hsub : ρ.finsupport (e.symm z) ⊆ s := by
    intro i hi
    have hne : ρ i (e.symm z) ≠ 0 := by
      simpa only [ρ.mem_finsupport, Function.mem_support] using hi
    apply hfinite.mem_toFinset.mpr
    exact ⟨e.symm z, hne, hz⟩
  change weightedForm ρ α (e.symm z) (chartFrame a z) = ∑ i ∈ s, g i z
  rw [weightedForm_apply_finset]
  apply Finset.sum_subset hsub
  intro i _ hi
  have hz0 : ρ i (e.symm z) = 0 := by
    by_contra hne
    apply hi
    simpa only [ρ.mem_finsupport, Function.mem_support] using hne
  simp [g, hz0]

/-- Generic gluing with the genuine original orientation structure. -/
theorem gluing [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
    (U : ι → Set M) (hUopen : ∀ i, IsOpen (U i))
    (hUcover : univ ⊆ ⋃ i, U i)
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M univ) (hρ : ρ.IsSubordinate U)
    (α : ι → (p : M) → ContinuousAlternatingMap ℝ
      (TangentSpace (𝓡 n) p) ℝ (Fin n))
    (hαne : ∀ i p, p ∈ U i → α i p ≠ 0)
    (hoverlap : ∀ i j p, p ∈ U i → p ∈ U j →
      ∃ c : ℝ, 0 < c ∧ α i p = c • α j p)
    (hαsmooth : ∀ (i : ι) (a : M), ContDiffOn ℝ ∞
      (fun x : Model n => α i ((extChartAt (𝓡 n) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 n) a).target ∩ (extChartAt (𝓡 n) a).symm ⁻¹' U i)) :
    ∃ orient : SmoothOrientation (n := n) M, orient.topForm = weightedForm ρ α ∧
      ∀ p i, p ∈ U i → ∀ v : Fin n → TangentSpace (𝓡 n) p,
        0 < α i p v → 0 < orient.topForm p v := by
  refine ⟨⟨weightedForm ρ α, weightedForm_nonvanishing U ρ hρ α hαne hoverlap,
    weightedForm_coefficients_smooth U hUopen ρ hρ α hαsmooth⟩, rfl, ?_⟩
  intro p i hi v hv
  exact weightedForm_positive U ρ hρ α hoverlap p i hi v hv
end KnotHolonomy.ProofExecution20261113.PositiveTopFormGluing










