import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
import KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections
open private Raw Smooth D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U spin from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private E Frame Frame.D Frame.op Frame.π Frame.maps Frame.smooth Frame.inv Frame.G
  Frame.unit Frame.gs Frame.deriv Window Window.i Window.j Window.π Window.W
  Window.pin Window.hpin Window.op Window.inv Window.a Window.b Window.left Window.right
  Window.ha Window.hb Window.step Window.transport Tags Covers from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Pins Pins.mk Pins.l Pins.r Pins.y Pins.label Pins.root Pins.a Pins.b from
  KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
open KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindowIndependent

universe u v

section

variable {K : Representative} {I : Type u} {S : Type v} [Fintype I]
    {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}

private def lifted (w : S → Window F) (h : Covers w) : Pins P B S (Tags w) := by
  refine Pins.mk (P := P) (B := B) (S := S) (T := Tags w)
    (fun t => Window.i (w t.1))
    (fun t => Window.j (w t.1))
    (fun t => Window.π (w t.1) t.2.val)
    (fun t => Window.left (w t.1) _ t.2.property)
    (fun t => Window.right (w t.1) _ t.2.property)
    ?_
    (fun t => t.1)
    (fun s => ⟨s,Window.pin (w s),Window.hpin (w s)⟩)
    (fun t => Window.a (w t.1) t.2.val)
    (fun t => Window.b (w t.1) t.2.val)
    (fun t => Window.ha (w t.1) _ t.2.property)
    (fun t => Window.hb (w t.1) _ t.2.property)
    ?_
    (fun c hc t => Window.transport (w t.1) c hc _ t.2.property)
  · intro i j p hi hj
    obtain ⟨s,hs,ht,x,hx,he⟩ := h i j p hi hj
    exact ⟨⟨s,x,hx⟩,hs,ht,he⟩
  · classical
    rintro ⟨s,x,hx⟩
    let p := (Window.π (w s)) x
    obtain ⟨σ,hs,hx',he⟩ := (Window.inv (w s)) x hx
    have hw : σ p ∈ (Window.W (w s)) := by
      dsimp only [p]
      rw [hx']
      exact hx
    let V := fun q => if h : σ q ∈ (Window.W (w s)) then (⟨σ q,h⟩ : {x // x ∈ (Window.W (w s))}) else ⟨x,hx⟩
    let τ : Complement K → E := fun q => (V q).val
    have hτ : τ =ᶠ[𝓝 p] σ := by
      filter_upwards [hs.continuousAt.eventually ((Window.op (w s)).mem_nhds hw :
        ∀ᶠ z in 𝓝 (σ p), z ∈ (Window.W (w s)))] with q hq
      change σ q ∈ Window.W (w s) at hq
      simp only [τ,V,dite_eq_left hq]
    have hr : (Window.π (w s)) ∘ τ =ᶠ[𝓝 p] id :=
      (hτ.fun_comp (Window.π (w s))).trans he
    have hτw : τ p ∈ (Window.W (w s)) := (V p).property
    refine ⟨fun q => ⟨s,V q⟩,?_,(Window.step (w s)) x τ (hs.congr_of_eventuallyEq hτ) hτw hr⟩
    exact hr.mono fun _ hq => ⟨rfl,rfl,hq,rfl⟩

end

theorem lifted_frame :
    ∀ (K : Representative) (I : Type u) (S : Type v) [Fintype I]
      (P : Partition K I) (B : I → Raw K)
      (F : ∀ i, Frame (Partition.U P i) (B i)) (w : S → Window F),
      Covers w →
      ∃ R : Pins P B S (Tags w),
        (∀ t : Tags w, Pins.l R t = Window.i (w t.1) ∧
          Pins.r R t = Window.j (w t.1) ∧
          Pins.y R t = Window.π (w t.1) t.2.val ∧ Pins.label R t = t.1 ∧
          Pins.a R t = Window.a (w t.1) t.2.val ∧
          Pins.b R t = Window.b (w t.1) t.2.val) ∧
        (∀ s, Pins.root R s = ⟨s,Window.pin (w s),Window.hpin (w s)⟩) ∧
        ∀ (i : I) (L : E →ₗ[ℝ] ℂ), Surjective L → ∀ r : ℝ, 0 < r →
          Frame.D (F i) = Metric.ball (0 : E) r ∩ {z | L z ≠ 0} →
          IsPreconnected (Frame.D (F i)) ∧
          ∀ (c : Complement K → ℍ),
            (∀ q ∈ Partition.U P i, Smooth c q ∧ ∀ v, D (B i) c q v = 0) →
            ∀ x y, x ∈ Frame.D (F i) → y ∈ Frame.D (F i) →
              c (Frame.π (F i) x) =
                spin (star (Frame.G (F i) x) * Frame.G (F i) y) (c (Frame.π (F i) y)) := by
  intro K I S inst P B F w h
  refine ⟨lifted w h, fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ => rfl, ?_⟩
  intro i L hs r hr hD
  have hc : IsPreconnected (Frame.D (F i)) := by
    rw [hD]
    exact transported_frame.1 L hs r hr
  refine ⟨hc, ?_⟩
  intro c hpar x y hx hy
  exact (transported_frame.2 K (Partition.U P i) (B i) (Frame.D (F i))
    (Frame.op (F i)) hc (Frame.π (F i)) (Frame.maps (F i)) (Frame.smooth (F i))
    (Frame.inv (F i)) (Frame.G (F i)) (Frame.unit (F i)) (Frame.gs (F i))
    (Frame.deriv (F i))).1 c hpar x y hx hy

private theorem checkedExpected :
  ∀ (K : Representative) (I : Type u) (S : Type v) [Fintype I]
      (P : Partition K I) (B : I → Raw K)
      (F : ∀ i, Frame (Partition.U P i) (B i)) (w : S → Window F),
      Covers w →
      ∃ R : Pins P B S (Tags w),
        (∀ t : Tags w, Pins.l R t = Window.i (w t.1) ∧
          Pins.r R t = Window.j (w t.1) ∧
          Pins.y R t = Window.π (w t.1) t.2.val ∧ Pins.label R t = t.1 ∧
          Pins.a R t = Window.a (w t.1) t.2.val ∧
          Pins.b R t = Window.b (w t.1) t.2.val) ∧
        (∀ s, Pins.root R s = ⟨s,Window.pin (w s),Window.hpin (w s)⟩) ∧
        ∀ (i : I) (L : E →ₗ[ℝ] ℂ), Surjective L → ∀ r : ℝ, 0 < r →
          Frame.D (F i) = Metric.ball (0 : E) r ∩ {z | L z ≠ 0} →
          IsPreconnected (Frame.D (F i)) ∧
          ∀ (c : Complement K → ℍ),
            (∀ q ∈ Partition.U P i, Smooth c q ∧ ∀ v, D (B i) c q v = 0) →
            ∀ x y, x ∈ Frame.D (F i) → y ∈ Frame.D (F i) →
              c (Frame.π (F i) x) =
                spin (star (Frame.G (F i) x) * Frame.G (F i) y) (c (Frame.π (F i) y)) := lifted_frame.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindowIndependent
