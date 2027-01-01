import P053E29OriginalQuotientAtlasRefinement

/-! Preserve every old chart and every point of its source in the actual
finite-window index. This permits literal same-coordinate germ inverses
for the original and refined native core spaces. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientAtlasAllRefinement
open P043LocalQuotientAtlas P043FiniteActionWindows
open P043QuotientAtlasRefinement (restrictSource)
universe u v w
variable {M X : Type u} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} [NeZero n] {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)

def Index := Σi : ι,(C i).source

def oldIndex (p : Index I C) : ι := p.1

def center (p : Index I C) : M := p.2.val

variable (cover : ∀p : M,∃i,p∈(C i).source)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k => base k p))

def window (p : Index I C) : WindowData (fun k => (base k).toHomeomorph)
    (center I C p) (C (oldIndex I C p)).source :=
  localData (fun k => (base k).toHomeomorph) base_zero base_add p.2.val (dichotomy p.2.val)
    (C p.1).source (C p.1).open_source p.2.property

def charts (p : Index I C) : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞ :=
  restrictSource I (C p.1)
    (window I C base base_zero base_add dichotomy p).domain
    (window I C base base_zero base_add dichotomy p).isOpen

theorem charts_source (p : Index I C) :
    (charts I C base base_zero base_add dichotomy p).source=
      (window I C base base_zero base_add dichotomy p).domain :=
  inter_eq_right.mpr (window I C base base_zero base_add dichotomy p).subset

theorem charts_source_subset (p : Index I C) :
    (charts I C base base_zero base_add dichotomy p).source⊆(C p.1).source :=
  inter_subset_left

theorem charts_target_subset (p : Index I C) :
    (charts I C base base_zero base_add dichotomy p).target⊆(C p.1).target :=
  inter_subset_left

theorem charts_value (p : Index I C) (q : M) :
    charts I C base base_zero base_add dichotomy p q=C p.1 q := rfl

theorem charts_inverse (p : Index I C) (z : NativeE m) :
    (charts I C base base_zero base_add dichotomy p).symm z=(C p.1).symm z := rfl

theorem charts_center (p : Index I C) :
    center I C p∈(charts I C base base_zero base_add dichotomy p).source := by
  rw [charts_source]
  exact (window I C base base_zero base_add dichotomy p).center

theorem every_old_center (i : ι) (p : M) (hp : p∈(C i).source) :
    p∈(charts I C base base_zero base_add dichotomy ⟨i,⟨p,hp⟩⟩).source :=
  charts_center I C base base_zero base_add dichotomy ⟨i,⟨p,hp⟩⟩

include cover in
theorem charts_cover (p : M) :
    ∃i,p∈(charts I C base base_zero base_add dichotomy i).source := by
  obtain ⟨i,hi⟩ := cover p
  exact ⟨⟨i,⟨p,hi⟩⟩,every_old_center I C base base_zero base_add dichotomy i p hi⟩

theorem arrow_source (k : ZMod n) (p q : Index I C) (z : NativeE m)
    (hz : z∈(changeMap I (charts I C base base_zero base_add dichotomy) base k p q).source) :
    z∈(changeMap I C base k p.1 q.1).source :=
  ⟨⟨hz.1.1.1,mem_univ _⟩,hz.2.1⟩

theorem arrow_value (k : ZMod n) (p q : Index I C) (z : NativeE m) :
    changeMap I (charts I C base base_zero base_add dichotomy) base k p q z=
      changeMap I C base k p.1 q.1 z := rfl

variable (P : M → X) (hPcont : Continuous P) (hPopen : IsOpenMap P)
  (hPsurj : Surjective P) (hPbase : ∀k p,P (base k p)=P p)
  (hPfibres : ∀p q,P p=P q ↔ ∃k,base k p=q)
  (orientation : ∀k i j z,z∈(changeMap I C base k i j).source →
    0<(fderiv ℝ (changeMap I C base k i j) z).det)

def data : CoverData I (charts I C base base_zero base_add dichotomy) base X where
  projection := P
  projection_continuous := hPcont
  projection_open := hPopen
  projection_surjective := hPsurj
  chart_cover := charts_cover I C base cover base_zero base_add dichotomy
  base_zero := base_zero
  base_add := base_add
  projection_base := hPbase
  global_fibres := hPfibres
  order p := (window I C base base_zero base_add dichotomy p).order
  order_pos p := (window I C base base_zero base_add dichotomy p).order_pos
  localIndex p := (window I C base base_zero base_add dichotomy p).localIndex
  local_invariant p k q hq := by
    rw [charts_source] at hq ⊢
    exact (window I C base base_zero base_add dichotomy p).invariant k q hq
  local_fibres p q r hq hr := by
    rw [charts_source] at hq hr
    exact (hPfibres q r).trans ((window I C base base_zero base_add dichotomy p).fibres q r hq hr)
  orientation k p q z hz := by
    change 0<(changeDerivative I (charts I C base base_zero base_add dichotomy) base k p q z).toContinuousLinearMap.det
    rw [changeDerivative_fderiv I (charts I C base base_zero base_add dichotomy) base k p q z hz]
    exact orientation k p.1 q.1 z (arrow_source I C base base_zero base_add dichotomy k p q z hz)

#print axioms every_old_center
#print axioms data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientAtlasAllRefinement
