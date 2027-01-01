import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04VelocityDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- Time-normalization really produces a unit-time geodesic of velocity v.
The bound uses the common GC03 time and phase radius, not a single ray. -/
theorem normalizedExp_is_unit_endpoint {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (p : Coord m) (hp : p ∈ K) (τ : ℝ)
    (ht : 0 < τ) (hτ : τ < D.time) (v : Coord m) (hv : ‖v‖ < τ*D.radius) :
    ∃ Y : ℝ → Coord m × Coord m, Y 0 = (p,v) ∧ (Y 1).1 = normalizedExp D p τ v ∧
      ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ inner ∧ HasDerivAt Y (spray g (Y t)) t := by
  have hw : ‖τ⁻¹ • v‖ < D.radius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul]
    exact (div_lt_iff₀ ht).mpr (by simpa [mul_comm] using hv)
  have hvm := in_tube hp hw
  refine ⟨reparam τ (D.flow (p,τ⁻¹ • v)),?_,?_,?_⟩
  · simp [reparam,D.initial _ hvm,smul_smul,ht.ne']
  · simp [normalizedExp,reparam]
  · intro t ht'
    have hdom : τ*t ∈ Icc (-D.time) D.time := by
      constructor
      · exact (neg_nonpos.mpr D.time_pos.le).trans (mul_nonneg ht.le ht'.1)
      · exact (mul_le_of_le_one_right ht.le ht'.2).trans hτ.le
    exact ⟨D.chart_bound _ hvm _ hdom,reparam_equation _ _ _ _ (D.equation _ hvm _ hdom)⟩
/-- Velocity Fréchet derivative for the concrete GC03 producer, at positive
normalizing time T/2 common to the compact zero section of this chart. -/
theorem actual_exp_velocity_derivative {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m))
    (hK : IsCompact K) (hKi : K ⊆ inner) (hi : IsOpen inner) (hio : inner ⊆ outer) (ho : IsOpen outer)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) outer)
    (hp : ∀ p ∈ outer, (g p).PosDef) (p : Coord m) (hpk : p ∈ K) :
    let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
    HasFDerivAt (normalizedExp D p (D.time/2)) (ContinuousLinearMap.id ℝ (Coord m)) 0 := by
  let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
  exact normalizedExp_velocity_derivative D hio p hpk
    (fun i j => ((hs i j) p (hio (hKi hpk))).contDiffAt (ho.mem_nhds (hio (hKi hpk))))
    (hp p (hio (hKi hpk))).det_pos.ne' _ (half_pos D.time_pos) (half_lt_self D.time_pos)
#print axioms normalizedExp_is_unit_endpoint
#print axioms actual_exp_velocity_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
