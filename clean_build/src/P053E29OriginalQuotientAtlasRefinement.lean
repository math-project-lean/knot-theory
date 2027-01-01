import P053E29OriginalFiniteActionWindows

/-! Restrict an existing genuine oriented chart cover to its actual finite
orbit windows. Chart functions and every tangent map are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientAtlasRefinement
open P043LocalQuotientAtlas P043FiniteActionWindows
universe u v w
variable {M X : Type u} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} [NeZero n] {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)

def restrictSource (e : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (U : Set M) (hU : IsOpen U) :
    PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞ where
  toPartialEquiv := (e.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
  open_source := (e.toOpenPartialHomeomorph.restrOpen U hU).open_source
  open_target := (e.toOpenPartialHomeomorph.restrOpen U hU).open_target
  contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left

theorem restrictSource_source (e : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (U : Set M) (hU : IsOpen U) :
    (restrictSource I e U hU).source=e.source∩U := rfl

variable (cover : ∀p : M, ∃i,p∈(C i).source)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k => base k p))

def oldIndex (p : M) : ι := (cover p).choose

theorem oldIndex_mem (p : M) : p∈(C (oldIndex I C cover p)).source :=
  (cover p).choose_spec

def window (p : M) : WindowData (fun k => (base k).toHomeomorph) p
    (C (oldIndex I C cover p)).source :=
  localData (fun k => (base k).toHomeomorph) base_zero base_add p (dichotomy p)
    (C (oldIndex I C cover p)).source (C (oldIndex I C cover p)).open_source
    (oldIndex_mem I C cover p)

def charts (p : M) : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞ :=
  restrictSource I (C (oldIndex I C cover p))
    (window I C base cover base_zero base_add dichotomy p).domain
    (window I C base cover base_zero base_add dichotomy p).isOpen

theorem charts_source (p : M) :
    (charts I C base cover base_zero base_add dichotomy p).source=
      (window I C base cover base_zero base_add dichotomy p).domain :=
  inter_eq_right.mpr (window I C base cover base_zero base_add dichotomy p).subset

theorem charts_target_subset (p : M) :
    (charts I C base cover base_zero base_add dichotomy p).target ⊆
      (C (oldIndex I C cover p)).target := fun _ hz => hz.1

theorem charts_cover (p : M) :
    ∃i,p∈(charts I C base cover base_zero base_add dichotomy i).source := by
  refine ⟨p,?_⟩
  rw [charts_source]
  exact (window I C base cover base_zero base_add dichotomy p).center

theorem arrow_source (k : ZMod n) (p q : M) (z : NativeE m)
    (hz : z∈(changeMap I (charts I C base cover base_zero base_add dichotomy) base k p q).source) :
    z∈(changeMap I C base k (oldIndex I C cover p) (oldIndex I C cover q)).source :=
  ⟨⟨hz.1.1.1,mem_univ _⟩,hz.2.1⟩

theorem arrow_value (k : ZMod n) (p q : M) (z : NativeE m) :
    changeMap I (charts I C base cover base_zero base_add dichotomy) base k p q z=
      changeMap I C base k (oldIndex I C cover p) (oldIndex I C cover q) z := rfl

variable (P : M → X) (hPcont : Continuous P) (hPopen : IsOpenMap P)
  (hPsurj : Surjective P) (hPbase : ∀k p,P (base k p)=P p)
  (hPfibres : ∀p q,P p=P q ↔ ∃k,base k p=q)
  (orientation : ∀k i j z,z∈(changeMap I C base k i j).source →
    0<(fderiv ℝ (changeMap I C base k i j) z).det)

def data : CoverData I (charts I C base cover base_zero base_add dichotomy) base X where
  projection := P
  projection_continuous := hPcont
  projection_open := hPopen
  projection_surjective := hPsurj
  chart_cover := charts_cover I C base cover base_zero base_add dichotomy
  base_zero := base_zero
  base_add := base_add
  projection_base := hPbase
  global_fibres := hPfibres
  order p := (window I C base cover base_zero base_add dichotomy p).order
  order_pos p := (window I C base cover base_zero base_add dichotomy p).order_pos
  localIndex p := (window I C base cover base_zero base_add dichotomy p).localIndex
  local_invariant p k q hq := by
    rw [charts_source] at hq ⊢
    exact (window I C base cover base_zero base_add dichotomy p).invariant k q hq
  local_fibres p q r hq hr := by
    rw [charts_source] at hq hr
    exact (hPfibres q r).trans
      ((window I C base cover base_zero base_add dichotomy p).fibres q r hq hr)
  orientation k p q z hz := by
    change 0 < (changeDerivative I (charts I C base cover base_zero base_add dichotomy) base k p q z).toContinuousLinearMap.det
    rw [changeDerivative_fderiv I (charts I C base cover base_zero base_add dichotomy) base k p q z hz]
    exact orientation k (oldIndex I C cover p) (oldIndex I C cover q) z
      (arrow_source I C base cover base_zero base_add dichotomy k p q z hz)

#print axioms data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientAtlasRefinement
