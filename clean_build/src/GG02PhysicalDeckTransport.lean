import Physical701HistoricalGG02FullCapTruncatedDistance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem ambientPathLength_physical_map
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (D : M → M) (sm : ContMDiff I I ∞ D)
    (iso : ∀ q u v,G (D q) (mfderiv I I D q u) (mfderiv I I D q v)=G q u v)
    {U V : Set M} (stay : MapsTo D U V) {a b : M} {l : ℝ}
    (h : ambientPathLength I G U a b l) : ambientPathLength I G V (D a) (D b) l := by
  induction h with
  | leg α reg ins =>
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed I G (D ∘ α) t) = ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hd := mfderiv_comp t (sm.mdifferentiable (by simp) _) ((reg t ht).mdifferentiableAt (by simp))
      have hd1 := congrArg (fun L => L (1:ℝ)) hd
      change mfderiv 𝓘(ℝ,ℝ) I (D ∘ α) t 1 = mfderiv I I D (α t) (mfderiv 𝓘(ℝ,ℝ) I α t 1) at hd1
      exact congrArg Real.sqrt ((congrArg (fun v : E => G (D (α t)) v v) hd1).trans (iso _ _ _))
    rw [← eq]
    exact .leg (D ∘ α) (fun t ht => (sm.contMDiffAt.of_le (by simp)).comp t (reg t ht)) (fun t ht => stay (ins ht))
  | join _ _ ih jh => exact .join ih jh

theorem ambientPathLength_periodic_deck
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (D : M → M) (sm : ContMDiff I I ∞ D)
    (iso : ∀ q u v,G (D q) (mfderiv I I D q u) (mfderiv I I D q v)=G q u v)
    (n : ℕ) (hn : 0<n) (period : ∀ q,D^[n] q=q)
    (U : Set M) (stable : MapsTo D U U) (a b : M) (l : ℝ) :
    ambientPathLength I G U (D a) (D b) l ↔ ambientPathLength I G U a b l := by
  have push {c d : M} : ambientPathLength I G U c d l → ambientPathLength I G U (D c) (D d) l :=
    ambientPathLength_physical_map I G D sm iso stable
  have iter (m : ℕ) {c d : M} (h : ambientPathLength I G U c d l) : ambientPathLength I G U (D^[m] c) (D^[m] d) l := by
    induction m with
    | zero => exact h
    | succ m ih => simpa only [Function.iterate_succ_apply'] using push ih
  constructor
  · intro h
    have r := iter (n-1) h
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at r
    simpa only [period] using r
  · exact push

theorem ambientIntrinsic_periodic_deck
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (D : M → M) (sm : ContMDiff I I ∞ D)
    (iso : ∀ q u v,G (D q) (mfderiv I I D q u) (mfderiv I I D q v)=G q u v)
    (n : ℕ) (hn : 0<n) (period : ∀ q,D^[n] q=q)
    (U : Set M) (stable : MapsTo D U U) (a b : M) :
    ambientIntrinsic I G U (D a) (D b)=ambientIntrinsic I G U a b := by
  have costs : (fun l => ambientPathLength I G U (D a) (D b) l)=(fun l=>ambientPathLength I G U a b l) := by
    funext l; exact propext (ambientPathLength_periodic_deck I G D sm iso n hn period U stable a b l)
  unfold ambientIntrinsic
  rw [costs]
#print axioms ambientIntrinsic_periodic_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
