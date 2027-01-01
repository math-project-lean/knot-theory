import P037SmoothGluing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
open P037SmoothGluing
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

variable {M N X E EM EN HM HN : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HM] [TopologicalSpace HN]
  [ChartedSpace HM M] [ChartedSpace HN N]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EN HN)

/-- The actual original tangent metric read in the inverse of a given chart.
Both tangent slots are pulled back by the manifold derivative. -/
def chartTensor (g : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (g (f.symm z)).bilinearComp
    (mfderiv 𝓘(ℝ,E) I f.symm z) (mfderiv 𝓘(ℝ,E) I f.symm z)

theorem chartTensor_apply (g : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (z v w : E) :
    chartTensor I g f z v w =
      g (f.symm z) (mfderiv 𝓘(ℝ,E) I f.symm z v)
        (mfderiv 𝓘(ℝ,E) I f.symm z w) := rfl

theorem chartTensor_symmetric (g : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (hg : ∀ p v w, g p v w = g p w v)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (z v w : E) :
    chartTensor I g f z v w = chartTensor I g f z w v := hg _ _ _

theorem chartTensor_positive (g : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (hg : ∀ p v, v ≠ 0 → 0 < g p v v)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (z : E) (hz : z ∈ f.target)
    (v : E) (hv : v ≠ 0) : 0 < chartTensor I g f z v v := by
  apply hg
  let h := (f.symm.isLocalDiffeomorphAt 𝓘(ℝ,E) I ∞ hz).mfderivToContinuousLinearEquiv (by simp)
  change h v ≠ 0
  intro he
  exact hv (h.injective (he.trans h.map_zero.symm))

/-- The real coordinate change induced by an overlap, with its actual
inverse-chart tangent map. This equality precedes any metric construction. -/
theorem cross_inverse_tangent
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (z : E) (hz : z ∈ ((f.symm.trans e).trans g).source) (v : E) :
    mfderiv 𝓘(ℝ,E) J g.symm (((f.symm.trans e).trans g) z)
      (fderiv ℝ ((f.symm.trans e).trans g) z v) =
      mfderiv I J e (f.symm z) (mfderiv 𝓘(ℝ,E) I f.symm z v) := by
  let c := (f.symm.trans e).trans g
  have heq : (fun y => g.symm (c y)) =ᶠ[𝓝 z] (fun y => e (f.symm y)) := by
    filter_upwards [c.open_source.mem_nhds hz] with y hy
    exact g.left_inv hy.2
  have he := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := J)
  have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c z := c.mdifferentiableAt (by simp) hz
  have hgi : MDifferentiableAt 𝓘(ℝ,E) J g.symm (c z) :=
    g.symm.mdifferentiableAt (by simp) (g.map_source hz.2)
  have hf : MDifferentiableAt 𝓘(ℝ,E) I f.symm z :=
    f.symm.mdifferentiableAt (by simp) hz.1.1
  have hd : MDifferentiableAt I J e (f.symm z) :=
    e.mdifferentiableAt (by simp) hz.1.2
  change mfderiv 𝓘(ℝ,E) J (g.symm ∘ c) z =
    mfderiv 𝓘(ℝ,E) J (e ∘ f.symm) z at he
  rw [mfderiv_comp z hgi hc, mfderiv_comp z hd hf, mfderiv_eq_fderiv] at he
  exact congrArg (fun D : E →L[ℝ] EN => D v) he

theorem chartTensor_cross
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I J e p u) (mfderiv I J e p v) = gM p u v)
    (z : E) (hz : z ∈ ((f.symm.trans e).trans g).source) (v w : E) :
    chartTensor J gN g (((f.symm.trans e).trans g) z)
      (fderiv ℝ ((f.symm.trans e).trans g) z v)
      (fderiv ℝ ((f.symm.trans e).trans g) z w) = chartTensor I gM f z v w := by
  rw [chartTensor_apply, cross_inverse_tangent I J e f g z hz v,
    cross_inverse_tangent I J e f g z hz w]
  change gN (g.symm (g (e (f.symm z)))) _ _ = _
  have hg : g.symm (g (e (f.symm z))) = e (f.symm z) := g.left_inv hz.2
  rw [hg]
  exact he _ hz.1.2 _ _

theorem lifted_cross_source_subset
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b) :
    ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
      (g.toOpenPartialHomeomorph.lift_openEmbedding hR)).source ⊆
      ((f.symm.trans e).trans g).source := by
  intro z hz
  change z ∈ f.target ∧ L (f.symm z) ∈ R '' g.source at hz
  obtain ⟨hf, y, hy, heq⟩ := hz
  obtain ⟨ha, hv⟩ := (bridge (f.symm z) y).mp heq.symm
  change (z ∈ f.target ∧ f.symm z ∈ e.source) ∧ e (f.symm z) ∈ g.source
  exact ⟨⟨hf, ha⟩, hv ▸ hy⟩

theorem lifted_cross_eqOn
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b) :
    EqOn ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
      (g.toOpenPartialHomeomorph.lift_openEmbedding hR))
      ((f.symm.trans e).trans g)
      ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
        (g.toOpenPartialHomeomorph.lift_openEmbedding hR)).source := by
  intro z hz
  change z ∈ f.target ∧ L (f.symm z) ∈ R '' g.source at hz
  obtain ⟨hz, y, hy, hxy⟩ := hz
  have hv := ((bridge (f.symm z) y).mp hxy.symm).2
  change (g.toOpenPartialHomeomorph.lift_openEmbedding hR) (L (f.symm z)) =
    g (e (f.symm z))
  rw [← hxy, OpenPartialHomeomorph.lift_openEmbedding_apply, hv]
  rfl

theorem chartTensor_lifted_cross
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I J e p u) (mfderiv I J e p v) = gM p u v)
    (z : E)
    (hz : z ∈ ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
      (g.toOpenPartialHomeomorph.lift_openEmbedding hR)).source) (v w : E) :
    let c := (f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
      (g.toOpenPartialHomeomorph.lift_openEmbedding hR)
    chartTensor J gN g (c z) (fderiv ℝ c z v) (fderiv ℝ c z w) =
      chartTensor I gM f z v w := by
  dsimp only
  let c := (f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
      (g.toOpenPartialHomeomorph.lift_openEmbedding hR)
  have hpoint := lifted_cross_eqOn I J e f g L R hL hR bridge hz
  have hderiv : fderiv ℝ c z = fderiv ℝ ((f.symm.trans e).trans g) z :=
    (Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hz)
      (lifted_cross_eqOn I J e f g L R hL hR bridge)).fderiv_eq
  rw [hpoint, hderiv]
  exact chartTensor_cross I J e f g gM gN he z
    (lifted_cross_source_subset I J e f g L R hL hR bridge hz) v w

/-- The derivative of the actual inverse cancels the derivative of the
actual overlap, on its genuine target. -/
theorem partial_right_tangent (e : PartialDiffeomorph I J M N ∞)
    (q : N) (hq : q ∈ e.target) (v : EN) :
    mfderiv I J e (e.symm q) (mfderiv J I e.symm q v) = v := by
  have heq : (e ∘ e.symm) =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_target.mem_nhds hq] with p hp
    exact e.right_inv hp
  have hd := heq.mfderiv_eq (I := J) (I' := J)
  change mfderiv J J (e ∘ e.symm) q = mfderiv J J id q at hd
  have hc := mfderiv_comp q (e.mdifferentiableAt (by simp) (e.map_target hq))
    (e.symm.mdifferentiableAt (by simp) hq)
  calc
    _ = mfderiv J J (e ∘ e.symm) q v :=
      congrArg (fun D : EN →L[ℝ] EN => D v) hc.symm
    _ = mfderiv J J id q v := congrArg (fun D : EN →L[ℝ] EN => D v) hd
    _ = v := by rw [mfderiv_id]; rfl

theorem inverse_overlap_isometry
    (e : PartialDiffeomorph I J M N ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I J e p u) (mfderiv I J e p v) = gM p u v)
    (q : N) (hq : q ∈ e.target) (u v : EN) :
    gM (e.symm q) (mfderiv J I e.symm q u) (mfderiv J I e.symm q v) =
      gN q u v := by
  have h := he (e.symm q) (e.map_target hq)
    (mfderiv J I e.symm q u) (mfderiv J I e.symm q v)
  rw [partial_right_tangent I J e q hq u,
    partial_right_tangent I J e q hq v] at h
  have hr : e (e.symm q) = q := e.right_inv hq
  rw [hr] at h
  exact h.symm

theorem same_inverse_tangent
    (f g : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (z : E) (hz : z ∈ (f.symm.trans g).source) (v : E) :
    mfderiv 𝓘(ℝ,E) I g.symm ((f.symm.trans g) z)
      (fderiv ℝ (f.symm.trans g) z v) = mfderiv 𝓘(ℝ,E) I f.symm z v := by
  let c := f.symm.trans g
  have heq : (g.symm ∘ c) =ᶠ[𝓝 z] f.symm := by
    filter_upwards [c.open_source.mem_nhds hz] with y hy
    exact g.left_inv hy.2
  have he := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)
  change mfderiv 𝓘(ℝ,E) I (g.symm ∘ c) z = mfderiv 𝓘(ℝ,E) I f.symm z at he
  rw [mfderiv_comp z (g.symm.mdifferentiableAt (by simp) (g.map_source hz.2))
    (c.mdifferentiableAt (by simp) hz), mfderiv_eq_fderiv] at he
  exact congrArg (fun D : E →L[ℝ] EM => D v) he

theorem chartTensor_same
    (f g : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (metric : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (z : E) (hz : z ∈ (f.symm.trans g).source) (v w : E) :
    chartTensor I metric g ((f.symm.trans g) z)
      (fderiv ℝ (f.symm.trans g) z v) (fderiv ℝ (f.symm.trans g) z w) =
      chartTensor I metric f z v w := by
  rw [chartTensor_apply, same_inverse_tangent I f g z hz v,
    same_inverse_tangent I f g z hz w]
  have hp : g.symm (g (f.symm z)) = f.symm z := g.left_inv hz.2
  change metric (g.symm (g (f.symm z))) _ _ = _
  rw [hp]
  rfl

variable {ι κ : Type*}

/-- The literal two-family chart cover on an already constructed carrier.
This also covers the shorter accepted signed-tail posting used by GG40. -/
def liftedChartFamily
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R) :
    ι ⊕ κ → OpenPartialHomeomorph X E
  | .inl i => (CM i).toOpenPartialHomeomorph.lift_openEmbedding hL
  | .inr j => (CN j).toOpenPartialHomeomorph.lift_openEmbedding hR

theorem liftedChartFamily_smooth
    (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b) (a b : ι ⊕ κ) :
    ContDiffOn ℝ ∞
      ((liftedChartFamily I J CM CN L R hL hR a).symm.trans
        (liftedChartFamily I J CM CN L R hL hR b))
      ((liftedChartFamily I J CM CN L R hL hR a).symm.trans
        (liftedChartFamily I J CM CN L R hL hR b)).source := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [liftedChartFamily, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((CM i).symm.trans (CM j)).contMDiffOn_toFun.contDiffOn
  · exact lifted_cross_smooth I J e (CM i) (CN j) L R hL hR bridge
  · exact lifted_cross_smooth J I e.symm (CN i) (CM j) R L hR hL
      (reverse_bridge e.toOpenPartialHomeomorph L R bridge)
  · simp only [liftedChartFamily, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((CN i).symm.trans (CN j)).contMDiffOn_toFun.contDiffOn

/-- The local tensors on the glued cover are the two original metrics,
read in their own actual charts. No choice of a replacement metric occurs. -/
def gluedTensor
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ) :
    ι ⊕ κ → E → E →L[ℝ] E →L[ℝ] ℝ
  | .inl i => chartTensor I gM (CM i)
  | .inr j => chartTensor J gN (CN j)

theorem gluedTensor_smooth
    (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (hM : ∀ i, ContDiffOn ℝ ∞ (chartTensor I gM (CM i)) (CM i).target)
    (hN : ∀ j, ContDiffOn ℝ ∞ (chartTensor J gN (CN j)) (CN j).target)
    (i : ι ⊕ κ) :
    ContDiffOn ℝ ∞ (gluedTensor I J CM CN gM gN i)
      (gluedCharts I J e CM CN i).target := by
  rcases i with i | j
  · exact hM i
  · exact hN j

theorem gluedTensor_symmetric
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (hM : ∀ p v w, gM p v w = gM p w v)
    (hN : ∀ p v w, gN p v w = gN p w v)
    (i : ι ⊕ κ) (z v w : E) :
    gluedTensor I J CM CN gM gN i z v w = gluedTensor I J CM CN gM gN i z w v := by
  rcases i with i | j
  · exact chartTensor_symmetric I gM hM (CM i) z v w
  · exact chartTensor_symmetric J gN hN (CN j) z v w

theorem gluedTensor_positive
    (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (hM : ∀ p v, v ≠ 0 → 0 < gM p v v)
    (hN : ∀ p v, v ≠ 0 → 0 < gN p v v)
    (i : ι ⊕ κ) (z : E) (hz : z ∈ (gluedCharts I J e CM CN i).target)
    (v : E) (hv : v ≠ 0) : 0 < gluedTensor I J CM CN gM gN i z v v := by
  rcases i with i | j
  · exact chartTensor_positive I gM hM (CM i) z hz v hv
  · exact chartTensor_positive J gN hN (CN j) z hz v hv

/-- The same all-pairs law on an arbitrary existing carrier with its two
actual open embeddings. Only the old overlap isometry is needed. -/
theorem liftedTensor_covariant
    (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I J e p u) (mfderiv I J e p v) = gM p u v)
    (a b : ι ⊕ κ) (z : E)
    (hz : z ∈ ((liftedChartFamily I J CM CN L R hL hR a).symm.trans
      (liftedChartFamily I J CM CN L R hL hR b)).source) (v w : E) :
    let c := (liftedChartFamily I J CM CN L R hL hR a).symm.trans
      (liftedChartFamily I J CM CN L R hL hR b)
    gluedTensor I J CM CN gM gN b (c z) (fderiv ℝ c z v) (fderiv ℝ c z w) =
      gluedTensor I J CM CN gM gN a z v w := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [liftedChartFamily, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact chartTensor_same I (CM i) (CM j) gM z hz v w
  · exact chartTensor_lifted_cross I J e (CM i) (CN j) L R hL hR bridge gM gN he z hz v w
  · exact chartTensor_lifted_cross J I e.symm (CN i) (CM j) R L hR hL
      (reverse_bridge e.toOpenPartialHomeomorph L R bridge)
      gN gM (inverse_overlap_isometry I J e gM gN he) z hz v w
  · simp only [liftedChartFamily, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact chartTensor_same J (CN i) (CN j) gN z hz v w

/-- Every pair of actual lifted charts obeys the two-slot transformation
law. The reverse cross law is derived from the forward overlap isometry. -/
theorem gluedTensor_covariant
    (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (gM : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (gN : N → EN →L[ℝ] EN →L[ℝ] ℝ)
    (he : ∀ p ∈ e.source, ∀ u v,
      gN (e p) (mfderiv I J e p u) (mfderiv I J e p v) = gM p u v)
    (a b : ι ⊕ κ) (z : E)
    (hz : z ∈ ((gluedCharts I J e CM CN a).symm.trans
      (gluedCharts I J e CM CN b)).source) (v w : E) :
    let c := (gluedCharts I J e CM CN a).symm.trans (gluedCharts I J e CM CN b)
    gluedTensor I J CM CN gM gN b (c z) (fderiv ℝ c z v) (fderiv ℝ c z w) =
      gluedTensor I J CM CN gM gN a z v w := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [gluedCharts, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact chartTensor_same I (CM i) (CM j) gM z hz v w
  · exact chartTensor_lifted_cross I J e (CM i) (CN j)
      (leftInclusion e.toOpenPartialHomeomorph) (rightInclusion e.toOpenPartialHomeomorph)
      (leftInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (rightInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (fun a b => left_right_eq_iff e.toOpenPartialHomeomorph a b)
      gM gN he z hz v w
  · exact chartTensor_lifted_cross J I e.symm (CN i) (CM j)
      (rightInclusion e.toOpenPartialHomeomorph) (leftInclusion e.toOpenPartialHomeomorph)
      (rightInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (leftInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (reverse_bridge e.toOpenPartialHomeomorph _ _
        (fun a b => left_right_eq_iff e.toOpenPartialHomeomorph a b))
      gN gM (inverse_overlap_isometry I J e gM gN he) z hz v w
  · simp only [gluedCharts, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
    exact chartTensor_same J (CN i) (CN j) gN z hz v w

#print axioms chartTensor_positive
#print axioms cross_inverse_tangent
#print axioms chartTensor_lifted_cross
#print axioms gluedTensor_smooth
#print axioms gluedTensor_positive
#print axioms gluedTensor_covariant
#print axioms liftedTensor_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
