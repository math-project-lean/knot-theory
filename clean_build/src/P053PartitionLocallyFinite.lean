import P053E28FiniteJets

/-! Finite native coordinate closures over an actual compact core. A locally
finite smooth family has only finitely many active supports on these compact
images, so one finite-order tensor bound controls every family member. This
also includes the cap tail pieces meeting the compact transition region. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1900000
open Set Function Filter Topology Metric
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeLocallyFinite
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable {X : Type*} [TopologicalSpace X] (A : NativeAtlasData X)

structure Closures (K : Set X) where
  labels : Finset K
  chart : labels→A.Chart
  center : labels→NativeE A.dimension
  radius : labels→ℝ
  radius_pos : ∀j,0<radius j
  inside : ∀j,closedBall (center j) (radius j)⊆A.domain (chart j)
  covers : K⊆⋃j : labels,A.projection (chart j) '' ball (center j) (radius j)

theorem exists_closures (K : Set X) (hK : IsCompact K) : Nonempty (Closures A K) := by
  classical
  have hex : ∀q : K,∃ (i : A.Chart) (z : NativeE A.dimension) (r : ℝ),0<r ∧
      closedBall z r⊆A.domain i ∧ A.projection i z=q.val := by
    intro q
    obtain ⟨i,z,hz,hzq⟩ := A.covers q.val
    obtain ⟨ε,hε,hεD⟩ := Metric.isOpen_iff.mp (A.domain_open i) z hz
    exact ⟨i,z,ε/2,half_pos hε,(closedBall_subset_ball (half_lt_self hε)).trans hεD,hzq⟩
  choose i z r hr hD hhit using hex
  let V : K→Set X := fun q=>A.projection (i q) '' ball (z q) (r q)
  have hVo : ∀q,IsOpen (V q) := fun q=>A.projection_open (i q) _ isOpen_ball ((ball_subset_closedBall).trans (hD q))
  have hcov : K⊆⋃q,V q := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,⟨z ⟨q,hq⟩,mem_ball_self (hr ⟨q,hq⟩),hhit ⟨q,hq⟩⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVo hcov
  refine ⟨{ labels:=s
            chart:=fun j=>i j.val
            center:=fun j=>z j.val
            radius:=fun j=>r j.val
            radius_pos:=fun j=>hr j.val
            inside:=fun j=>hD j.val
            covers:=?_ }⟩
  intro q hq
  obtain ⟨j,hj,hqj⟩ := mem_iUnion₂.mp (hs hq)
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,hqj⟩

def closures (K : Set X) (hK : IsCompact K) : Closures A K := Classical.choice (exists_closures A K hK)

variable {K : Set X} (P : Closures A K) {ι : Type*} (f : ι→X→ℝ)
  (hf : ∀i a,ContDiffOn ℝ ∞ (f i ∘ A.projection a) (A.domain a))
  (hlf : LocallyFinite (fun i=>tsupport (f i)))

def compactImage : Set X := ⋃j : P.labels,A.projection (P.chart j) '' closedBall (P.center j) (P.radius j)

theorem compactImage_compact : IsCompact (compactImage A P) :=
  isCompact_iUnion (fun j=>(isCompact_closedBall (P.center j) (P.radius j)).image_of_continuousOn
    ((A.projection_continuous (P.chart j)).mono (P.inside j)))

include hf hlf in
theorem exists_bound (m : ℕ) : ∃C : ℝ,0≤C ∧ ∀i j k,k≤m→∀z∈closedBall (P.center j) (P.radius j),
    ‖iteratedFDeriv ℝ k (f i ∘ A.projection (P.chart j)) z‖≤C := by
  classical
  let active : Set ι := {i | (tsupport (f i)∩compactImage A P).Nonempty}
  have hact : active.Finite := hlf.finite_nonempty_inter_compact (compactImage_compact A P)
  letI : Fintype active := hact.fintype
  have hb : ∀i : active,∀j : P.labels,∀k : Fin (m+1),∃C : ℝ,0≤C ∧
      ∀z∈closedBall (P.center j) (P.radius j),‖iteratedFDeriv ℝ k.val (f i.val ∘ A.projection (P.chart j)) z‖≤C := by
    intro i j k
    have ho := A.domain_open (P.chart j)
    have hc := (hf i.val (P.chart j)).continuousOn_iteratedFDerivWithin (m:=k.val) (by simp) ho.uniqueDiffOn
    have hc' : ContinuousOn (iteratedFDeriv ℝ k.val (f i.val ∘ A.projection (P.chart j))) (A.domain (P.chart j)) :=
      hc.congr (fun z hz=>(iteratedFDerivWithin_of_isOpen k.val ho hz).symm)
    obtain ⟨C,hC⟩ := (isCompact_closedBall (P.center j) (P.radius j)).bddAbove_image (hc'.norm.mono (P.inside j))
    exact ⟨max 0 C,le_max_left _ _,fun z hz=>(hC ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩
  choose C hC hCb using hb
  have hnonneg : 0≤∑i,∑j,∑k,C i j k := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
    (fun j _=>Finset.sum_nonneg (fun k _=>hC i j k)))
  refine ⟨∑i,∑j,∑k,C i j k,hnonneg,?_⟩
  intro i j k hk z hz
  by_cases hi : i∈active
  · apply (hCb ⟨i,hi⟩ j ⟨k,Nat.lt_succ_of_le hk⟩ z hz).trans
    calc
      C ⟨i,hi⟩ j ⟨k,Nat.lt_succ_of_le hk⟩≤∑l,C ⟨i,hi⟩ j l :=
        Finset.single_le_sum (fun l _=>hC ⟨i,hi⟩ j l) (Finset.mem_univ _)
      _≤∑l,∑k,C ⟨i,hi⟩ l k := Finset.single_le_sum
        (fun l _=>Finset.sum_nonneg (fun k _=>hC ⟨i,hi⟩ l k)) (Finset.mem_univ _)
      _≤∑l,∑j,∑k,C l j k := Finset.single_le_sum
        (fun l _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>hC l j k))) (Finset.mem_univ _)
  · have hnz : A.projection (P.chart j) z∉tsupport (f i) := by
      intro hh
      exact hi ⟨A.projection (P.chart j) z,hh,mem_iUnion.mpr ⟨j,⟨z,hz,rfl⟩⟩⟩
    have he : (f i ∘ A.projection (P.chart j))=ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnz).comp_tendsto
        ((A.projection_continuous (P.chart j)).continuousAt ((A.domain_open _).mem_nhds (P.inside j hz)))
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using hnonneg

def derivativeRange (m : ℕ) : Set ℝ := {v | ∃i : ι,∃j : P.labels,∃k≤m,
  ∃z∈closedBall (P.center j) (P.radius j),v=‖iteratedFDeriv ℝ k (f i ∘ A.projection (P.chart j)) z‖}
def derivativeBound (m : ℕ) : ℝ := max 0 (sSup (derivativeRange A P f m))+1

theorem derivativeBound_positive (m : ℕ) : 0<derivativeBound A P f m := by
  unfold derivativeBound
  linarith [le_max_left (0:ℝ) (sSup (derivativeRange A P f m))]

include hf hlf in
theorem finite_bound (m k : ℕ) (hk : k≤m) (i : ι) (j : P.labels)
    (z : NativeE A.dimension) (hz : z∈closedBall (P.center j) (P.radius j)) :
    ‖iteratedFDeriv ℝ k (f i ∘ A.projection (P.chart j)) z‖≤derivativeBound A P f m := by
  obtain ⟨C,hC,hCb⟩ := exists_bound A P f hf hlf m
  have hb : BddAbove (derivativeRange A P f m) :=
    ⟨C,by rintro v ⟨i,j,k,hk,z,hz,rfl⟩;exact hCb i j k hk z hz⟩
  have hh := le_csSup hb (show ‖iteratedFDeriv ℝ k (f i ∘ A.projection (P.chart j)) z‖∈derivativeRange A P f m
    from ⟨i,j,k,hk,z,hz,rfl⟩)
  unfold derivativeBound
  linarith [le_max_right (0:ℝ) (sSup (derivativeRange A P f m))]

#print axioms exists_closures
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeLocallyFinite
