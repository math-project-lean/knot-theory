import P037GlobalSignedCore

/-! Present an existing finite physical quotient in its genuine local
uniformizers. Each local chart keeps its actual local stabilizer order;
all global deck-induced arrows between charts are retained. The geometric
projection, fibre laws and orientations are supplied by the preserved
cover, not by an analytic conclusion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientAtlas
open P037OriginalFlat

universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)

abbrev changeMap (k : ZMod n) (i j : ι) := globalDeckChange I C base k i j

theorem change_source (k : ZMod n) (i j : ι) (z : NativeE m) :
    z∈(changeMap I C base k i j).source ↔
      z∈(C i).target ∧ base k ((C i).symm z)∈(C j).source :=
  ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_univ _⟩,h.2⟩⟩

def changeDerivative (k : ZMod n) (i j : ι) (z : NativeE m) :
    NativeE m ≃L[ℝ] NativeE m := by
  classical
  exact if hz : z∈(changeMap I C base k i j).source then
    (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) ∞
      (changeMap I C base k i j) hz).mfderivToContinuousLinearEquiv (by simp)
  else ContinuousLinearEquiv.refl ℝ _

theorem changeDerivative_eq (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(changeMap I C base k i j).source) :
    (changeDerivative I C base k i j z).toContinuousLinearMap=
      fderivWithin ℝ (changeMap I C base k i j) (changeMap I C base k i j).source z := by
  rw [changeDerivative,dif_pos hz]
  rw [IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,mfderiv_eq_fderiv,
    fderivWithin_of_isOpen (changeMap I C base k i j).open_source hz]
  rfl

theorem changeDerivative_fderiv (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(changeMap I C base k i j).source) :
    (changeDerivative I C base k i j z).toContinuousLinearMap=
      fderiv ℝ (changeMap I C base k i j) z := by
  rw [changeDerivative_eq I C base k i j z hz,
    fderivWithin_of_isOpen (changeMap I C base k i j).open_source hz]

theorem chart_left (i : ι) (p : M) (hp : p∈(C i).source) :
    (C i).symm.toPartialEquiv ((C i).toPartialEquiv p)=p :=
  (C i).left_inv hp

theorem chart_right (i : ι) (z : NativeE m) (hz : z∈(C i).target) :
    (C i).toPartialEquiv ((C i).symm.toPartialEquiv z)=z :=
  (C i).right_inv hz

/-- Local geometric input for an actual finite quotient. Local orders may
be one on regular charts and n on genuine branch-axis charts. -/
structure CoverData (X : Type u) [TopologicalSpace X] where
  projection : M → X
  projection_continuous : Continuous projection
  projection_open : IsOpenMap projection
  projection_surjective : Surjective projection
  chart_cover : ∀ p : M, ∃ i, p∈(C i).source
  base_zero : ∀ p, base 0 p=p
  base_add : ∀ k l p, base (k+l) p=base k (base l p)
  projection_base : ∀ k p, projection (base k p)=projection p
  global_fibres : ∀ p q, projection p=projection q ↔ ∃k,base k p=q
  order : ι → ℕ
  order_pos : ∀ i, 0<order i
  localIndex : (i : ι) → ZMod (order i) →+ ZMod n
  local_invariant : ∀ i k p, p∈(C i).source → base (localIndex i k) p∈(C i).source
  local_fibres : ∀ i p q, p∈(C i).source → q∈(C i).source →
    (projection p=projection q ↔ ∃ k,base (localIndex i k) p=q)
  orientation : ∀ k i j z, z∈(changeMap I C base k i j).source →
    0<(changeDerivative I C base k i j z).toLinearEquiv.toLinearMap.det

variable {X : Type u} [TopologicalSpace X] (D : CoverData I C base X)

structure Arrow where
  source : ι
  target : ι
  shift : ZMod n

theorem local_source (i : ι) (k : ZMod (D.order i)) :
    (changeMap I C base (D.localIndex i k) i i).source=(C i).target := by
  ext z
  rw [change_source]
  exact ⟨And.left,fun hz => ⟨hz,D.local_invariant i k _ ((C i).map_target hz)⟩⟩

include D in
theorem base_neg (k : ZMod n) (p : M) : base (-k) (base k p)=p := by
  rw [←D.base_add,neg_add_cancel,D.base_zero]

theorem deck_projection (i : ι) (k : ZMod (D.order i)) (z : NativeE m)
    (hz : z∈(C i).target) :
    D.projection ((C i).symm (changeMap I C base (D.localIndex i k) i i z))=
      D.projection ((C i).symm z) := by
  change D.projection ((C i).symm (C i (base (D.localIndex i k) ((C i).symm z))))=_
  rw [chart_left I C i (base (D.localIndex i k) ((C i).symm.toPartialEquiv z))
    (D.local_invariant i k _ ((C i).map_target hz)),D.projection_base]

/-- Same true charts and all physical finite-action arrows. -/
def atlas : NativeAtlasData X where
  dimension := m
  Chart := ι
  domain i := (C i).target
  domain_open i := (C i).open_target
  projection i z := D.projection ((C i).symm z)
  projection_continuous i := D.projection_continuous.comp_continuousOn
    (C i).symm.toOpenPartialHomeomorph.continuousOn
  projection_open i U hU hsub := by
    change IsOpen ((D.projection ∘ (C i).symm) '' U)
    rw [Set.image_comp]
    exact D.projection_open _
      ((C i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hsub)
  covers p := by
    obtain ⟨q,rfl⟩ := D.projection_surjective p
    obtain ⟨i,hi⟩ := D.chart_cover q
    exact ⟨i,C i q,(C i).map_source hi,congrArg D.projection ((C i).left_inv hi)⟩
  order := D.order
  order_pos := D.order_pos
  deck i k := changeMap I C base (D.localIndex i k) i i
  deck_mem i k z hz :=
    (C i).map_source (D.local_invariant i k _ ((C i).map_target hz))
  deck_zero i z hz := by
    change C i (base (D.localIndex i 0) ((C i).symm z))=z
    rw [map_zero,D.base_zero,chart_right I C i z hz]
  deck_add i k l z hz := by
    change C i (base (D.localIndex i (k+l)) ((C i).symm z))=
      C i (base (D.localIndex i k) ((C i).symm
        (C i (base (D.localIndex i l) ((C i).symm z)))))
    rw [map_add,D.base_add,
      chart_left I C i (base (D.localIndex i l) ((C i).symm.toPartialEquiv z))
        (D.local_invariant i l _ ((C i).map_target hz))]
  deck_projection := deck_projection I C base D
  projection_fibres i z w hz hw := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (D.local_fibres i _ _ ((C i).map_target hz) ((C i).map_target hw)).mp h
      refine ⟨k,?_⟩
      change C i (base (D.localIndex i k) ((C i).symm z))=w
      change base (D.localIndex i k) ((C i).symm.toPartialEquiv z)=(C i).symm.toPartialEquiv w at hk
      rw [hk,chart_right I C i w hw]
    · rintro ⟨k,hk⟩
      exact (deck_projection I C base D i k z hz).symm.trans
        (congrArg (fun y => D.projection ((C i).symm y)) hk)
  deck_smooth i k := by
    rw [←local_source I C base D i k]
    exact contMDiffOn_iff_contDiffOn.mp (changeMap I C base (D.localIndex i k) i i).contMDiffOn
  deckDerivative i k := changeDerivative I C base (D.localIndex i k) i i
  deckDerivative_eq i k z hz := by
    rw [←local_source I C base D i k] at hz ⊢
    exact changeDerivative_eq I C base (D.localIndex i k) i i z hz
  Arrow := Arrow (ι:=ι) (n:=n)
  sourceChart := Arrow.source
  targetChart := Arrow.target
  arrowDomain a := (changeMap I C base a.shift a.source a.target).source
  arrowDomain_open a := (changeMap I C base a.shift a.source a.target).open_source
  arrowDomain_subset _ _ hz := hz.1.1
  arrow a := changeMap I C base a.shift a.source a.target
  arrow_mem a z hz := (C a.target).map_source hz.2
  arrow_projection a z hz := by
    change D.projection ((C a.target).symm (C a.target
      (base a.shift ((C a.source).symm z))))=_
    rw [chart_left I C a.target (base a.shift ((C a.source).symm.toPartialEquiv z)) hz.2,D.projection_base]
  arrow_smooth a := contMDiffOn_iff_contDiffOn.mp
    (changeMap I C base a.shift a.source a.target).contMDiffOn
  derivative a := changeDerivative I C base a.shift a.source a.target
  derivative_eq a z hz := changeDerivative_eq I C base a.shift a.source a.target z hz

/-- All local and cross-chart finite actions form the original quotient groupoid. -/
def laws : NativeAtlasLaws (atlas I C base D) where
  identity i := ⟨i,i,0⟩
  identity_source _ := rfl
  identity_target _ := rfl
  identity_domain i := by
    ext z
    change z∈(changeMap I C base 0 i i).source ↔ z∈(C i).target
    rw [change_source,D.base_zero]
    exact ⟨And.left,fun hz => ⟨hz,(C i).map_target hz⟩⟩
  identity_apply i z hz := by
    change C i (base 0 ((C i).symm z))=z
    rw [D.base_zero]
    exact (C i).right_inv hz
  inverse a := ⟨a.target,a.source,-a.shift⟩
  inverse_source _ := rfl
  inverse_target _ := rfl
  inverse_involutive a := by cases a; simp
  inverse_mem a z hz := by
    change Arrow (ι:=ι) (n:=n) at a
    change NativeE m at z
    change z∈(changeMap I C base a.shift a.source a.target).source at hz
    change changeMap I C base a.shift a.source a.target z∈
      (changeMap I C base (-a.shift) a.target a.source).source
    rw [change_source]
    refine ⟨(C a.target).map_source hz.2,?_⟩
    change base (-a.shift) ((C a.target).symm (C a.target
      (base a.shift ((C a.source).symm z))))∈(C a.source).source
    rw [chart_left I C a.target (base a.shift ((C a.source).symm.toPartialEquiv z)) hz.2,base_neg I C base D]
    exact (C a.source).map_target hz.1.1
  inverse_apply a z hz := by
    change Arrow (ι:=ι) (n:=n) at a
    change NativeE m at z
    change z∈(changeMap I C base a.shift a.source a.target).source at hz
    change C a.source (base (-a.shift) ((C a.target).symm
      (C a.target (base a.shift ((C a.source).symm z)))))=z
    rw [chart_left I C a.target (base a.shift ((C a.source).symm.toPartialEquiv z)) hz.2,base_neg I C base D]
    exact (C a.source).right_inv hz.1.1
  compose a b _ := ⟨a.source,b.target,b.shift+a.shift⟩
  compose_source _ _ _ := rfl
  compose_target _ _ _ := rfl
  compose_mem a b hab z hz hw := by
    change Arrow (ι:=ι) (n:=n) at a b
    change NativeE m at z
    change z∈(changeMap I C base a.shift a.source a.target).source at hz
    change changeMap I C base a.shift a.source a.target z∈
      (changeMap I C base b.shift b.source b.target).source at hw
    change a.target=b.source at hab
    change z∈(changeMap I C base (b.shift+a.shift) a.source b.target).source
    rw [change_source]
    refine ⟨hz.1.1,?_⟩
    have hb : base b.shift ((C b.source).symm (C a.target
        (base a.shift ((C a.source).symm z))))∈(C b.target).source := hw.2
    rw [←hab,chart_left I C a.target (base a.shift ((C a.source).symm.toPartialEquiv z)) hz.2] at hb
    rwa [D.base_add]
  compose_apply a b hab z hz _ := by
    change Arrow (ι:=ι) (n:=n) at a b
    change NativeE m at z
    change z∈(changeMap I C base a.shift a.source a.target).source at hz
    change a.target=b.source at hab
    change C b.target (base (b.shift+a.shift) ((C a.source).symm z))=
      C b.target (base b.shift ((C b.source).symm
        (C a.target (base a.shift ((C a.source).symm z)))))
    rw [←hab,chart_left I C a.target (base a.shift ((C a.source).symm.toPartialEquiv z)) hz.2,D.base_add]
  deckArrow i k := ⟨i,i,D.localIndex i k⟩
  deckArrow_source _ _ := rfl
  deckArrow_target _ _ := rfl
  deckArrow_domain i k := local_source I C base D i k
  deckArrow_apply _ _ _ _ := rfl
  lift_complete i j z w hz hw h := by
    change ι at i j
    change NativeE m at z w
    change z∈(C i).target at hz
    change w∈(C j).target at hw
    change D.projection ((C i).symm z)=D.projection ((C j).symm w) at h
    obtain ⟨k,hk⟩ := (D.global_fibres ((C i).symm z) ((C j).symm w)).mp h
    refine ⟨⟨i,j,k⟩,rfl,rfl,?_,?_⟩
    · change z∈(changeMap I C base k i j).source
      rw [change_source]
      exact ⟨hz,hk.symm ▸ (C j).map_target hw⟩
    · change C j (base k ((C i).symm z))=w
      change base k ((C i).symm.toPartialEquiv z)=(C j).symm.toPartialEquiv w at hk
      rw [hk,chart_right I C j w hw]
  arrow_orientation a z hz := D.orientation a.shift a.source a.target z hz
  deck_orientation i k z hz := D.orientation (D.localIndex i k) i i z
    ((local_source I C base D i k).symm ▸ hz)

theorem projection_read (i : ι) (z : NativeE m) :
    (atlas I C base D).projection i z=D.projection ((C i).symm z) := rfl

theorem order_read (i : ι) : (atlas I C base D).order i=D.order i := rfl

theorem deck_read (i : ι) (k : ZMod (D.order i)) (z : NativeE m) :
    (atlas I C base D).deck i k z=C i (base (D.localIndex i k) ((C i).symm z)) := rfl

theorem arrow_read (a : (atlas I C base D).Arrow) (z : NativeE m) :
    (atlas I C base D).arrow a z=C a.target (base a.shift ((C a.source).symm z)) := rfl

/-- Reuse the original native metric on the very same chosen chart family.
The only extra matching is the original full finite-action metric law. -/
def metric (g : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover I C D.chart_cover))
    (hglobal : ∀ k i j z, z∈(changeMap I C base k i j).source →
      ∀ v w, g.tensor j (changeMap I C base k i j z)
        (fderiv ℝ (changeMap I C base k i j) z v)
        (fderiv ℝ (changeMap I C base k i j) z w)=g.tensor i z v w) :
    NativeMetricData (atlas I C base D) where
  tensor := g.tensor
  smooth := g.smooth
  symmetric := g.symmetric
  positive := g.positive
  deck_covariant i k z hz v w := by
    have hmem : z∈(changeMap I C base (D.localIndex i k) i i).source :=
      (local_source I C base D i k).symm ▸ hz
    have hd := changeDerivative_fderiv I C base (D.localIndex i k) i i z hmem
    change g.tensor i (changeMap I C base (D.localIndex i k) i i z)
      (changeDerivative I C base (D.localIndex i k) i i z v)
      (changeDerivative I C base (D.localIndex i k) i i z w)=g.tensor i z v w
    have hv : changeDerivative I C base (D.localIndex i k) i i z v =
        fderiv ℝ (changeMap I C base (D.localIndex i k) i i) z v :=
      congrArg (fun f : NativeE m →L[ℝ] NativeE m => f v) hd
    have hw : changeDerivative I C base (D.localIndex i k) i i z w =
        fderiv ℝ (changeMap I C base (D.localIndex i k) i i) z w :=
      congrArg (fun f : NativeE m →L[ℝ] NativeE m => f w) hd
    rw [hv,hw]
    exact hglobal (D.localIndex i k) i i z hmem v w
  arrow_covariant a z hz v w := by
    have hd := changeDerivative_fderiv I C base a.shift a.source a.target z hz
    change g.tensor a.target (changeMap I C base a.shift a.source a.target z)
      (changeDerivative I C base a.shift a.source a.target z v)
      (changeDerivative I C base a.shift a.source a.target z w)=g.tensor a.source z v w
    have hv : changeDerivative I C base a.shift a.source a.target z v =
        fderiv ℝ (changeMap I C base a.shift a.source a.target) z v :=
      congrArg (fun f : NativeE m →L[ℝ] NativeE m => f v) hd
    have hw : changeDerivative I C base a.shift a.source a.target z w =
        fderiv ℝ (changeMap I C base a.shift a.source a.target) z w :=
      congrArg (fun f : NativeE m →L[ℝ] NativeE m => f w) hd
    rw [hv,hw]
    exact hglobal a.shift a.source a.target z hz v w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientAtlas
