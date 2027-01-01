import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04NearbyEndpointRemainder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
def endpointLinear {m : ℕ} : (Coord m × Coord m) →L[ℝ] Coord m :=
  ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
theorem joint_zero_derivative {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) (p : Coord m) (hp : p ∈ K)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hn : (g p).det ≠ 0)
    (τ : ℝ) (hτ : 0 < τ) (hT : τ < D.time) :
    HasFDerivAt (fun z : Coord m × Coord m => normalizedExp D z.1 τ z.2) endpointLinear (p,0) := by
  have R := nearby_endpoint_remainder D hio p hp hs hn τ hτ hT
  have ez : normalizedExp D p τ 0 = p := by
    obtain ⟨d,hd,h⟩ := R 1 zero_lt_one
    have e := h p 0 (by simpa using hd) (by simpa using hd)
    apply sub_eq_zero.mp
    simpa using e
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨d,hd,h⟩ := R η hη
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d,hd,?_⟩
  intro u hu
  rw [dist_zero_right] at hu
  have hq : dist (p+u.1) p < d := by
    simpa [dist_eq_norm] using (norm_fst_le u).trans_lt hu
  have h' := h (p+u.1) u.2 hq ((norm_snd_le u).trans_lt hu)
  change ‖normalizedExp D (p+u.1) τ (0+u.2) - normalizedExp D p τ 0 - (u.1+u.2)‖ ≤ η*‖u‖
  rw [zero_add,ez]
  calc
    _ = ‖normalizedExp D (p+u.1) τ u.2 - (p+u.1) - u.2‖ := by congr 1; abel
    _ ≤ η * ‖u.2‖ := h'
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_snd_le u) hη.le
/-- Genuine GC05 input: the germ of (base,exp) has the invertible
triangular linearization (a,b) ↦ (a,a+b) along the zero section. -/
def diagonalLinear (m : ℕ) : (Coord m × Coord m) ≃L[ℝ] (Coord m × Coord m) where
  toFun z := (z.1,z.1+z.2)
  invFun z := (z.1,z.2-z.1)
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp
  map_add' := by intro z w; ext <;> simp <;> abel
  map_smul' := by intro a z; ext <;> simp [smul_add]
  continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
theorem actual_diagonal_linearization {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m))
    (hK : IsCompact K) (hKi : K ⊆ inner) (hi : IsOpen inner) (hio : inner ⊆ outer) (ho : IsOpen outer)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) outer)
    (hp : ∀ p ∈ outer, (g p).PosDef) (p : Coord m) (hpk : p ∈ K) :
    let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
    HasFDerivAt (fun z : Coord m × Coord m => (z.1, normalizedExp D z.1 (D.time/2) z.2))
      (diagonalLinear m).toContinuousLinearMap (p,0) := by
  let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
  have h := joint_zero_derivative D hio p hpk
    (fun i j => ((hs i j) p (hio (hKi hpk))).contDiffAt (ho.mem_nhds (hio (hKi hpk))))
    (hp p (hio (hKi hpk))).det_pos.ne' _ (half_pos D.time_pos) (half_lt_self D.time_pos)
  exact (hasFDerivAt_fst (𝕜 := ℝ)).prodMk h
#print axioms joint_zero_derivative
#print axioms actual_diagonal_linearization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
