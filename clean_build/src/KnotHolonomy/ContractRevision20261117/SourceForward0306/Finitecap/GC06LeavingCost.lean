import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06IntrinsicDistance
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
inductive Visits (g : MetricCoeff m) (U : Set (Coord m)) : Coord m → Coord m → Coord m → ℝ → Prop where
  | seg (X : ℝ → Coord m) (a b t : ℝ) (ht : t ∈ Icc a b) (reg : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 X s)
      (inside : MapsTo X (Icc a b) U) : Visits g U (X a) (X b) (X t) (pathLength g X a b)
  | left {x y z w : Coord m} {l k : ℝ} : Visits g U x y w l → PiecewiseLength g U y z k → Visits g U x z w (l+k)
  | right {x y z w : Coord m} {l k : ℝ} : PiecewiseLength g U x y l → Visits g U y z w k → Visits g U x z w (l+k)
theorem visits_split {U : Set (Coord m)} (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x)
    {x y w : Coord m} {l : ℝ} (h : Visits g U x y w l) :
    ∃ j k, l = j+k ∧ PiecewiseLength g U x w j ∧ PiecewiseLength g U w y k := by
  induction h with
  | seg X a b s ht reg inside =>
    let V := fun t => Real.sqrt (metricSquare g (X t) (deriv X t))
    have sp : ContinuousOn V (Icc a b) := by
      intro t h
      have dx := continuous_derivative_at (reg t h)
      have gx (i j : Fin m) := (gu _ (inside h) i j).comp (reg t h).continuousAt
      have ev (i : Fin m) : ContinuousAt (fun s => deriv X s i) t := (continuous_apply i).continuousAt.comp dx
      apply ContinuousAt.continuousWithinAt; apply ContinuousAt.sqrt
      apply point_sum; intro i _; apply point_sum; intro j _
      exact ((ev i).mul (gx i j)).mul (ev j)
    have l : Icc a s ⊆ Icc a b := fun x hx => ⟨hx.1,hx.2.trans ht.2⟩
    have r : Icc s b ⊆ Icc a b := fun x hx => ⟨ht.1.trans hx.1,hx.2⟩
    exact ⟨_,_,(intervalIntegral.integral_add_adjacent_intervals ((sp.mono l).intervalIntegrable_of_Icc ht.1)
      ((sp.mono r).intervalIntegrable_of_Icc ht.2)).symm,.seg X a s ht.1 (fun t h => reg t (l h)) (fun _ h => inside (l h)),
      .seg X s b ht.2 (fun t h => reg t (r h)) (fun _ h => inside (r h))⟩
  | left _ other ih =>
    obtain ⟨j,k,rfl,hj,hk⟩ := ih
    exact ⟨_,_,add_assoc _ _ _,hj,.join hk other⟩
  | right other _ ih =>
    obtain ⟨j,k,rfl,hj,hk⟩ := ih
    exact ⟨_,_,(add_assoc _ _ _).symm,.join other hj,hk⟩
theorem length_nonneg {U : Set (Coord m)} {x y : Coord m} {l : ℝ} (h : PiecewiseLength g U x y l) : 0 ≤ l := by
  induction h with
  | seg X a b hab _ _ => exact intervalIntegral.integral_nonneg_of_forall hab (fun t => Real.sqrt_nonneg _)
  | join _ _ lh rh => exact add_nonneg lh rh
theorem strict_leaving_cost (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (U : Set (Coord m)) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∃ R > 0, ∃ δ > 0, δ ≤ R ∧ ∀ p ∈ K, ∀ q, dist q p < δ → ∀ w l,
      R ≤ dist w p → Visits g U p q w l → rho B p q < l := by
  obtain ⟨R,hr,c,hc,δ,hd,dr,cover,bar,small⟩ := uniform_radial_barrier A B hK hi hs hp
  refine ⟨R,hr,δ,hd,dr,?_⟩
  intro p pk q hq w l hw visit
  obtain ⟨j,k,rfl,hj,hk⟩ := visits_split gu visit
  have L := integrated_barrier A B hi hs hp U gu p R c (cover p pk) (bar p pk) hj
  have cutoff := show cutRadius c R (dist w p) (rho B p w) = c from if_neg (not_lt.mpr hw)
  rw [cutoff] at L
  have z : cutRadius c R (dist p p) (rho B p p) = 0 := by simp [cutRadius,hr,normal_zero A B p pk,hc.le]
  rw [z,sub_zero] at L
  linarith [small p pk q hq,length_nonneg hk]
#print axioms strict_leaving_cost
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
