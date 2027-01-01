import Incoming738PhysicalSeparator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001
universe u

theorem incoming738_invariant_iterate (n : ℕ) (F : incomingCapBall → ℝ)
    (inv : ∀ q,F (incomingMetricDeck n 1 q)=F q) (j : ℕ) (q : incomingCapBall) :
    F ((incomingMetricDeck n 1)^[j] q)=F q := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',inv,ih]

theorem incoming738_continuous_descent (n : ℕ) (hn : 0<n) (F : incomingCapBall → ℝ)
    (cf : Continuous F) (inv : ∀ q,F (incomingMetricDeck n 1 q)=F q) :
    ∃ f : incomingCapBall → ℝ,Continuous f ∧ ∀ q,f (incomingNativeBallMap n q)=F q := by
  classical
  let sec := fun y=>Classical.choose (incomingNativeBallMap_surjective n hn y)
  have right (y) : incomingNativeBallMap n (sec y)=y := Classical.choose_spec (incomingNativeBallMap_surjective n hn y)
  let f := F ∘ sec
  have pull (q) : f (incomingNativeBallMap n q)=F q := by
    obtain ⟨j,hj⟩ := (actualIncomingBallProjection_fibre_fin n hn q (sec (incomingNativeBallMap n q))).mp (right _)
    change F (sec (incomingNativeBallMap n q))=F q
    rw [hj]
    exact incoming738_invariant_iterate n F inv j.val q
  refine ⟨f,?_,pull⟩
  apply (actualIncomingBall_quotient n hn).continuous_iff.mpr
  have eq : f ∘ incomingNativeBallMap n=F := funext pull
  rw [eq]
  exact cf

theorem incoming738_downstairs_separator (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
    (hS : S.GeometryConditions) (hn : 0<n) (a b : incomingCapBall)
    (different : incomingNativeBallMap n a ≠ incomingNativeBallMap n b) :
    ∃ (F f : incomingCapBall → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧ Continuous f ∧
      (∀ q,f (incomingNativeBallMap n q)=F q) ∧
      (∀ q,F (incomingMetricDeck n 1 q)=F q) ∧
      f (incomingNativeBallMap n a)=0 ∧ f (incomingNativeBallMap n b)=1 ∧
      ∃ C : Set incomingCapBall, IsCompact C ∧ (∀ q∉C,f q=1) ∧
      ∃ K : ℝ,0<K ∧ ∀ q v,
        abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (incomingGlobalTensor x d S hn q v v) := by
  obtain ⟨F,sF,inv,fa,fb,C,hC,out,K,hK,bd⟩ := incoming738_physical_separator x d S hS hn a b different
  obtain ⟨f,cf,pull⟩ := incoming738_continuous_descent n hn F sF.continuous inv
  refine ⟨F,f,sF,cf,pull,inv,by rw [pull,fa],by rw [pull,fb],
    incomingNativeBallMap n '' C,hC.image (incomingNativeBallMap n).continuous,?_,K,hK,bd⟩
  intro y hy
  obtain ⟨q,rfl⟩ := incomingNativeBallMap_surjective n hn y
  rw [pull]
  exact out q (fun hq=>hy ⟨q,hq,rfl⟩)
#print axioms incoming738_continuous_descent
#print axioms incoming738_downstairs_separator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
