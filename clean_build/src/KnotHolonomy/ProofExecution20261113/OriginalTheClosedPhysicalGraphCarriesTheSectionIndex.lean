import KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 990000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter MeasureTheory
open scoped _root_.Topology BigOperators ENNReal

open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure

open KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure
open private MainEvidence OX OY old OldTargets OldRealizes from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure
open private OldCore RevCore RX OldJet RevJet ZeroCoordinate OldGraph RY RevTargets RevGraph oldR Tensor revR rev JetLink to_rev to_old from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure
open private linked_norm linked_defect linked_zero_defect paired_equiv linked_add linked_smul from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure

namespace KnotHolonomy.ProofExecution20261113.OriginalTheClosedPhysicalGraphCarriesTheSectionIndex

universe u

section

/-- Take the image in the ambient space, retaining the actual carrier maps. -/
private theorem core_image.{v,w,z} {X : Type u} {Y : Type v} {V : Type w} {W : Type z}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (U : Submodule ℝ V) (H : Submodule ℝ W)
    (IX : P ≃ₗᵢ[ℝ] U) (IY : Q ≃ₗᵢ[ℝ] H) (G : Set (X × Y)) (G' : Set (V × W))
    (hdom : ∀ x y, (x,y) ∈ G → x ∈ P ∧ y ∈ Q)
    (hiff : ∀ (x : P) (y : Q), (x.val,y.val) ∈ G ↔ ((IX x).val,(IY y).val) ∈ G') :
    G = (fun z : U × H => ((IX.symm z.1).val,(IY.symm z.2).val)) ''
      ((fun z : U × H => (z.1.val,z.2.val)) ⁻¹' G') := by
  apply Set.ext
  rintro ⟨x,y⟩
  constructor
  · intro h
    have hm := hdom x y h
    let a : P := ⟨x,hm.1⟩
    let b : Q := ⟨y,hm.2⟩
    exact ⟨(IX a,IY b),(hiff a b).mp h,
      Prod.ext (congrArg Subtype.val (IX.symm_apply_apply a))
        (congrArg Subtype.val (IY.symm_apply_apply b))⟩
  · rintro ⟨⟨a,b⟩,ha,he⟩
    rw [← he]
    apply (hiff (IX.symm a) (IY.symm b)).mpr
    rw [IX.apply_symm_apply,IY.apply_symm_apply]
    exact ha

private theorem project_link.{v,w,z} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (R : A → B → Prop) (T : C → D → Prop) (f : A → C) (g : B → D)
    (hf : Continuous f) (hg : Continuous g) (ht : ∀ a b, R a b → T (f a) (g b))
    (a : A) (b : B) (h : (a,b) ∈ closure {p : A × B | R p.1 p.2}) :
    (f a,g b) ∈ closure {p : C × D | T p.1 p.2} := by
  have hm : MapsTo (fun p : A × B => (f p.1,g p.2)) {p | R p.1 p.2}
      {p : C × D | T p.1 p.2} := fun p hp => ht p.1 p.2 hp
  exact hm.closure ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd)) h

private theorem pair_length.{v,w,z} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C] [NormedAddCommGroup D]
    (x : WithLp 2 (A × B)) (y : WithLp 2 (C × D))
    (h₁ : ‖y.fst‖ = ‖x.fst‖) (h₂ : ‖y.snd‖ = ‖x.snd‖) : ‖y‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (WithLp.prod_norm_sq_eq_of_L2 y).trans
    ((congrArg₂ (fun a b : ℝ => a^2+b^2) h₁ h₂).trans
      (WithLp.prod_norm_sq_eq_of_L2 x).symm)

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
  (S : ASDSetup.Raw.{u} d ν ω₀)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private def PairLink (x : OY S) (y : RY S) : Prop :=
  JetLink S 0 (S.order - 1) x.ofLp.1 y.ofLp.1 ∧ JetLink S 2 (S.order - 1) x.ofLp.2 y.ofLp.2

private def OldRead (x : OY S) (r₀ : Tensor S 0) (r₂ : Tensor S 2) : Prop :=
  (∀ᵐ q ∂S.measure, oldR S r₀ q = S.weight q • x.ofLp.1 0 q) ∧
  (∀ᵐ q ∂S.measure, oldR S r₂ q = S.weight q • x.ofLp.2 0 q)

private def RevRead (y : RY S) (r₀ : Tensor S 0) (r₂ : Tensor S 2) : Prop :=
  (∀ᵐ q ∂S.measure, revR S r₀ q = S.weight q • y.ofLp.1 0 q) ∧
  (∀ᵐ q ∂S.measure, revR S r₂ q = S.weight q • y.ofLp.2 0 q)

/-- Apply the defect limit to one degree before constructing the target pair. -/
private theorem coordinate_read (p k : ℕ) (x : OldJet S p k) (y : RevJet S p k)
    (h : (x,y) ∈ closure {z : OldJet S p k × RevJet S p k | JetLink S p k z.1 z.2})
    (r : Tensor S p) :
    (∀ᵐ q ∂S.measure, oldR S r q = S.weight q • x 0 q) ↔
    (∀ᵐ q ∂S.measure, revR S r q = S.weight q • y 0 q) := by
  exact linked_defect (μ := S.measure) (E := ZeroCoordinate p)
    (F := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)))
    (JetLink S p k) (fun a => a 0) (fun b => b 0)
    (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 0)
    (oldR S r) (revR S r) S.weight
    (fun _ _ hh => linked_zero_defect S (p := p) (k := k) hh r) x y h

private theorem pair_read (x : OY S) (y : RY S)
    (h : (x,y) ∈ closure {z : OY S × RY S | PairLink S z.1 z.2})
    (r₀ : Tensor S 0) (r₂ : Tensor S 2) :
    OldRead S x r₀ r₂ ↔ RevRead S y r₀ r₂ := by
  have hs := project_link (PairLink S) (JetLink S 0 (S.order - 1))
    (fun a => a.fst) (fun b => b.fst)
    (WithLp.continuous_fst (p := 2) (α := _) (β := _))
    (WithLp.continuous_fst (p := 2) (α := _) (β := _))
    (fun _ _ hh => hh.1) x y h
  have ht := project_link (PairLink S) (JetLink S 2 (S.order - 1))
    (fun a => a.snd) (fun b => b.snd)
    (WithLp.continuous_snd (p := 2) (α := _) (β := _))
    (WithLp.continuous_snd (p := 2) (α := _) (β := _))
    (fun _ _ hh => hh.2) x y h
  exact and_congr (coordinate_read S 0 (S.order - 1) x.fst y.fst hs r₀)
    (coordinate_read S 2 (S.order - 1) x.snd y.snd ht r₂)

private theorem pair_norm {x : OY S} {y : RY S} (h : PairLink S x y) : ‖y‖ = ‖x‖ := by
  exact pair_length x y (linked_norm S (p := 0) (k := S.order - 1) h.1)
    (linked_norm S (p := 2) (k := S.order - 1) h.2)

open private smooth_weightedJet_measurable same_norm from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure

/-- Record equality before the two different integrability predicates are instantiated. -/
private def retain_tensor {X : Type u} {P : X → Prop} {Q : Subtype P → Prop}
    (x : X) (h : P x) (q : Q ⟨x,h⟩) : {b : Subtype Q // x = b.val.val} :=
  ⟨⟨⟨x,h⟩,q⟩,Eq.refl x⟩

private def revised_lift (p k : ℕ) (a : OldCore S p k) :
    {b : RevCore S p k // a.val.val = b.val.val} := by
  refine retain_tensor a.val.val ?_ ?_
  · exact ⟨a.val.property.1,fun j =>
      (a.val.property.2 j).mono
        (smooth_weightedJet_measurable S a.val.val a.val.property.1 j.val).aestronglyMeasurable
        (Eventually.of_forall fun q => (same_norm S a.val.val a.val.property.1 j.val q).le)⟩
  · exact a.property

private def original_lift (hm : MainEvidence S) (p k : ℕ) (b : RevCore S p k) :
    {a : OldCore S p k // b.val.val = a.val.val} := by
  refine retain_tensor b.val.val ?_ ?_
  · exact ⟨b.val.property.1,fun j =>
      (b.val.property.2 j).mono (hm.1 p b.val.val b.val.property.1 j.val)
        (Eventually.of_forall fun q => (same_norm S b.val.val b.val.property.1 j.val q).ge)⟩
  · exact b.property

private def revised_core (p k : ℕ) (a : OldCore S p k) : RevCore S p k :=
  (revised_lift S p k a).val

private def original_core (hm : MainEvidence S) (p k : ℕ) (b : RevCore S p k) : OldCore S p k :=
  (original_lift S hm p k b).val

private theorem to_rev_value (p k : ℕ) (a : OldCore S p k) :
    a.val.val = (revised_core S p k a).val.val :=
  (revised_lift S p k a).property

private theorem to_old_value (hm : MainEvidence S) (p k : ℕ) (b : RevCore S p k) :
    (original_core S hm p k b).val.val = b.val.val :=
  (original_lift S hm p k b).property.symm

private theorem core_link (p k : ℕ) (a : OldCore S p k) (b : RevCore S p k)
    (h : a.val.val = b.val.val) :
    JetLink S p k (old S p k a) (rev S p k b) :=
  ⟨a,b,Eq.refl (old S p k a),Eq.refl (rev S p k b),h⟩

private theorem link_pair (x₀ : OldJet S 0 (S.order - 1)) (x₂ : OldJet S 2 (S.order - 1))
    (y₀ : RevJet S 0 (S.order - 1)) (y₂ : RevJet S 2 (S.order - 1))
    (h₀ : JetLink S 0 (S.order - 1) x₀ y₀) (h₂ : JetLink S 2 (S.order - 1) x₂ y₂) :
    PairLink S (WithLp.toLp 2 (x₀,x₂)) (WithLp.toLp 2 (y₀,y₂)) :=
  ⟨h₀,h₂⟩

private def self_dual (t : Tensor S 2) (F : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  ∀ q, t q = (F q).toContinuousMultilinearMap ∧
    ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q

private def old_pair (a : OldCore S 0 (S.order - 1)) (b : OldCore S 2 (S.order - 1)) : OY S :=
  WithLp.toLp 2 (old S 0 (S.order - 1) a,old S 2 (S.order - 1) b)

private def rev_pair (a : RevCore S 0 (S.order - 1)) (b : RevCore S 2 (S.order - 1)) : RY S :=
  WithLp.toLp 2 (rev S 0 (S.order - 1) a,rev S 2 (S.order - 1) b)

/-- Form the target subtype and retain its witness before evaluating either jet. -/
private theorem lift_target.{v,w,z,i,j,k,l}
    {A : Type u} {B : Type v} {C : Type w} {D : Type z} {X : Type i} {Y : Type j}
    {V : Type k} {F : Type l} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : Submodule ℝ Y) (R : X → Y → Prop) (f : A → B → X) (g : C → D → Y)
    (s : A → C) (t : B → D) (m : B → V) (n : D → V) (H : V → F → Prop)
    (he : ∀ b, m b = n (t b)) (hr : ∀ a b, R (f a b) (g (s a) (t b)))
    (hq : (Q : Set Y) = closure {y | ∃ c d w, y = g c d ∧ H (n d) w})
    (x : X) (hx : ∃ a b w, x = f a b ∧ H (m b) w) :
    ∃ y : Q, R x y.val := by
  obtain ⟨a,b,w,rfl,hw⟩ := hx
  have hy : g (s a) (t b) ∈ (Q : Set Y) := by
    rw [hq]
    exact subset_closure ⟨s a,t b,w,rfl,(congrArg (fun v => H v w) (he b)).mp hw⟩
  exact ⟨⟨g (s a) (t b),hy⟩,hr a b⟩

private theorem target_to_rev
    (htgt : (actualGraphTarget S : Set (RY S)) = closure (RevTargets S)) :
    ∀ x ∈ OldTargets S, ∃ y : actualGraphTarget S, PairLink S x y.val :=
  lift_target (V := Tensor S 2) (F := ASDClosedGraph.TwoForm S.bundle) (actualGraphTarget S) (PairLink S) (old_pair S) (rev_pair S)
    (revised_core S 0 (S.order - 1)) (revised_core S 2 (S.order - 1))
    (fun b => b.val.val) (fun b => b.val.val) (self_dual S)
    (to_rev_value S 2 (S.order - 1))
    (fun a b => link_pair S
      (old S 0 (S.order - 1) a) (old S 2 (S.order - 1) b)
      (rev S 0 (S.order - 1) (revised_core S 0 (S.order - 1) a))
      (rev S 2 (S.order - 1) (revised_core S 2 (S.order - 1) b))
      (core_link S 0 (S.order - 1) a (revised_core S 0 (S.order - 1) a) (to_rev_value S 0 (S.order - 1) a))
      (core_link S 2 (S.order - 1) b (revised_core S 2 (S.order - 1) b) (to_rev_value S 2 (S.order - 1) b))) htgt

private theorem target_to_old (hm : MainEvidence S) (Q : Submodule ℝ (OY S))
    (hQ : (Q : Set (OY S)) = closure (OldTargets S)) :
    ∀ y ∈ RevTargets S, ∃ x : Q, PairLink S x.val y :=
  lift_target (V := Tensor S 2) (F := ASDClosedGraph.TwoForm S.bundle) Q (fun y x => PairLink S x y) (rev_pair S) (old_pair S)
    (original_core S hm 0 (S.order - 1)) (original_core S hm 2 (S.order - 1))
    (fun b => b.val.val) (fun b => b.val.val) (self_dual S)
    (fun b => (to_old_value S hm 2 (S.order - 1) b).symm)
    (fun a b => link_pair S
      (old S 0 (S.order - 1) (original_core S hm 0 (S.order - 1) a))
      (old S 2 (S.order - 1) (original_core S hm 2 (S.order - 1) b))
      (rev S 0 (S.order - 1) a) (rev S 2 (S.order - 1) b)
      (core_link S 0 (S.order - 1) (original_core S hm 0 (S.order - 1) a) a (to_old_value S hm 0 (S.order - 1) a))
      (core_link S 2 (S.order - 1) (original_core S hm 2 (S.order - 1) b) b (to_old_value S hm 2 (S.order - 1) b))) hQ

private theorem target_components (x : OY S) (h : x ∈ closure (OldTargets S)) :
    x.ofLp.1 ∈ closure (range (old S 0 (S.order - 1))) ∧
    x.ofLp.2 ∈ closure (range (old S 2 (S.order - 1))) := by
  have hp : MapsTo (fun y : OY S => y.ofLp.1) (OldTargets S) (range (old S 0 (S.order - 1))) := by
    rintro _ ⟨a,b,F,rfl,_⟩
    exact ⟨a,rfl⟩
  have hq : MapsTo (fun y : OY S => y.ofLp.2) (OldTargets S) (range (old S 2 (S.order - 1))) := by
    rintro _ ⟨a,b,F,rfl,_⟩
    exact ⟨b,rfl⟩
  exact ⟨hp.closure (WithLp.continuous_fst (p := 2) (α := _) (β := _)) h,hq.closure (WithLp.continuous_snd (p := 2) (α := _) (β := _)) h⟩

/-- Pair the completed outputs while keeping the original self-dual test. -/
private theorem target_isometry (hm : MainEvidence S) (Q : Submodule ℝ (OY S))
    (hq : (Q : Set (OY S)) = closure (OldTargets S))
    (htgt : (actualGraphTarget S : Set (RY S)) = closure (RevTargets S)) :
    ∃ IY : Q ≃ₗᵢ[ℝ] actualGraphTarget S, ∀ y : Q, ∀ r₀ r₂,
      OldRead S y.val r₀ r₂ ↔ RevRead S (IY y).val r₀ r₂ := by
  obtain ⟨IY,_,hY⟩ := paired_equiv Q (actualGraphTarget S) (PairLink S)
    (OldTargets S) (RevTargets S) hq htgt
    (target_to_rev S htgt) (target_to_old S hm Q hq)
    (fun {_ _ _ _} h h' =>
      ⟨linked_add S hm (p := 0) (k := S.order - 1) h.1 h'.1,
       linked_add S hm (p := 2) (k := S.order - 1) h.2 h'.2⟩)
    (fun c {_ _} h =>
      ⟨linked_smul S hm (p := 0) (k := S.order - 1) c h.1,
       linked_smul S hm (p := 2) (k := S.order - 1) c h.2⟩)
    (fun {_ _} h => pair_norm S h)
  exact ⟨IY,fun y => pair_read S y.val (IY y).val (hY y)⟩

private def SourceMatch (hm : MainEvidence S) (x : OX S) (z : RX S) : Prop :=
  (∀ a : OldCore S 1 S.order, x = old S 1 S.order a →
    z = rev S 1 S.order (revised_core S 1 S.order a)) ∧
  (∀ b : RevCore S 1 S.order, z = rev S 1 S.order b →
    x = old S 1 S.order (original_core S hm 1 S.order b))

/-- Matching both dense ranges determines the two pointwise equalities on the source. -/
private theorem range_isometry.{v,w,z}
    {A : Type u} {B : Type v} {X : Type w} {Y : Type z}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (R : X → Y → Prop)
    (f : A → X) (g : B → Y) (s : A → B) (t : B → A)
    (hp : (P : Set X) = closure (range f)) (hq : (Q : Set Y) = closure (range g))
    (hf : ∀ a, R (f a) (g (s a))) (hg : ∀ b, R (f (t b)) (g b))
    (hplus : ∀ {x a y b}, R x y → R a b → R (x+a) (y+b))
    (hsmul : ∀ (c : ℝ) {x y}, R x y → R (c • x) (c • y))
    (hn : ∀ {x y}, R x y → ‖y‖ = ‖x‖) :
    ∃ I : P ≃ₗᵢ[ℝ] Q, ∀ x : P,
      (∀ a : A, x.val = f a → (I x).val = g (s a)) ∧
      (∀ b : B, (I x).val = g b → x.val = f (t b)) := by
  have left (a : A) : f a ∈ (P : Set X) := by
    rw [hp]
    exact subset_closure (mem_range_self a)
  have right (b : B) : g b ∈ (Q : Set Y) := by
    rw [hq]
    exact subset_closure (mem_range_self b)
  have hab : ∀ x ∈ range f, ∃ y : Q, R x y.val := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨g (s a),right (s a)⟩,hf a⟩
  have hba : ∀ y ∈ range g, ∃ x : P, R x.val y := by
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨f (t b),left (t b)⟩,hg b⟩
  obtain ⟨I,hI,_⟩ := paired_equiv P Q R (range f) (range g) hp hq hab hba hplus hsmul hn
  refine ⟨I,fun x => ⟨?_,?_⟩⟩
  · intro a hx
    have hr : R x.val (g (s a)) := by rw [hx]; exact hf a
    exact congrArg Subtype.val (hI x ⟨g (s a),right (s a)⟩ hr)
  · intro b hy
    have hr : R (f (t b)) (I x).val := by rw [hy]; exact hg b
    have he := hI ⟨f (t b),left (t b)⟩ (I x) hr
    exact congrArg Subtype.val (I.injective he.symm)

private theorem source_isometry (hm : MainEvidence S) (P : Submodule ℝ (OX S))
    (hp : (P : Set (OX S)) = closure (range (old S 1 S.order)))
    (hsrc : (actualGraphSource S : Set (RX S)) = closure (range (rev S 1 S.order))) :
    ∃ IX : P ≃ₗᵢ[ℝ] actualGraphSource S, ∀ x : P, SourceMatch S hm x.val (IX x).val :=
  range_isometry P (actualGraphSource S) (JetLink S 1 S.order)
    (old S 1 S.order) (rev S 1 S.order) (revised_core S 1 S.order) (original_core S hm 1 S.order)
    hp hsrc
    (fun a => core_link S 1 S.order a (revised_core S 1 S.order a) (to_rev_value S 1 S.order a))
    (fun b => core_link S 1 S.order (original_core S hm 1 S.order b) b (to_old_value S hm 1 S.order b))
    (fun {_ _ _ _} h h' => linked_add S hm (p := 1) (k := S.order) h h')
    (fun c {_ _} h => linked_smul S hm (p := 1) (k := S.order) c h)
    (fun {_ _} h => linked_norm S (p := 1) (k := S.order) h)

/-- The differential expression involves only the shared tensor. Its coefficient
maps, native connection and self-dual projection are the original ones. -/
private def differential_at_zero (r₀ : Tensor S 0) (r₂ : Tensor S 2)
    (F : ASDClosedGraph.TwoForm S.bundle) (t : Tensor S 1) : Prop :=
  let v : Tensor S 1 := fun q => S.weight q • t q
  ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
    S.measure S.reference S.nativeAdjoint 0 v F ∧
  (∀ᵐ q ∂S.measure, ∀ s : S.bundle.Fiber q,
    ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 v q s) ∧
  (∀ᵐ q ∂S.measure, r₂ q =
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap)

/-- Retain the two physical tensors and the entire derivative certificate together. -/
private theorem send_core (hm : MainEvidence S) (x : OX S) (y : OY S)
    (z : RX S) (w : actualGraphTarget S) (hs : SourceMatch S hm x z)
    (ht : ∀ r₀ r₂, OldRead S y r₀ r₂ ↔ RevRead S w.val r₀ r₂)
    (h : (x,y) ∈ OldGraph S 0) : (z,w.val) ∈ RevGraph S 0 := by
  refine Exists.elim h fun b hb => Exists.elim hb fun t₀ ht₀ =>
    Exists.elim ht₀ fun t₂ ht₂ => Exists.elim ht₂ fun r₀ hr =>
      Exists.elim hr fun r₂ hr' => Exists.elim hr' fun F hg => ?_
  have hy : y = WithLp.toLp 2 (t₀.val,t₂.val) := hg.2.1
  have hread : OldRead S y r₀ r₂ := by
    rw [hy]
    exact ⟨hg.2.2.2.1,hg.2.2.2.2.1⟩
  have hnew := (ht r₀ r₂).mp hread
  have hd : differential_at_zero S r₀ r₂ F b.val.val := hg.2.2.2.2.2
  have hc := congrArg (differential_at_zero S r₀ r₂ F) (to_rev_value S 1 S.order b)
  exact ⟨revised_core S 1 S.order b,actualTargetScalarPart S w,actualTargetTwoPart S w,
    r₀,r₂,F,hs.1 b hg.1,rfl,w.property,hnew.1,hnew.2,hc.mp hd⟩

private theorem receive_core (hm : MainEvidence S) (x : OX S) (y : OY S)
    (z : RX S) (w : actualGraphTarget S) (hs : SourceMatch S hm x z)
    (ht : ∀ r₀ r₂, OldRead S y r₀ r₂ ↔ RevRead S w.val r₀ r₂)
    (hy : y ∈ closure (OldTargets S))
    (h : (z,w.val) ∈ RevGraph S 0) : (x,y) ∈ OldGraph S 0 := by
  refine Exists.elim h fun b hb => Exists.elim hb fun t₀ ht₀ =>
    Exists.elim ht₀ fun t₂ ht₂ => Exists.elim ht₂ fun r₀ hr =>
      Exists.elim hr fun r₂ hr' => Exists.elim hr' fun F hg => ?_
  have hw : w.val = WithLp.toLp 2 (t₀.val,t₂.val) := hg.2.1
  have hread : RevRead S w.val r₀ r₂ := by
    rw [hw]
    exact ⟨hg.2.2.2.1,hg.2.2.2.2.1⟩
  have hold := (ht r₀ r₂).mpr hread
  have hc := target_components S y hy
  have hd : differential_at_zero S r₀ r₂ F b.val.val := hg.2.2.2.2.2
  have he := congrArg (differential_at_zero S r₀ r₂ F) (to_old_value S hm 1 S.order b)
  exact ⟨original_core S hm 1 S.order b,⟨y.ofLp.1,hc.1⟩,⟨y.ofLp.2,hc.2⟩,
    r₀,r₂,F,hs.2 b hg.1,rfl,hy,hold.1,hold.2,he.mpr hd⟩

private theorem core_domain (P : Submodule ℝ (OX S)) (Q : Submodule ℝ (OY S))
    (hp : (P : Set (OX S)) = closure (range (old S 1 S.order)))
    (hq : (Q : Set (OY S)) = closure (OldTargets S))
    (x : OX S) (y : OY S) (h : (x,y) ∈ OldGraph S 0) : x ∈ P ∧ y ∈ Q := by
  change x ∈ (P : Set (OX S)) ∧ y ∈ (Q : Set (OY S))
  rw [hp,hq]
  refine Exists.elim h fun b hb => Exists.elim hb fun _ ht₀ =>
    Exists.elim ht₀ fun _ ht₂ => Exists.elim ht₂ fun _ hr =>
      Exists.elim hr fun _ hr' => Exists.elim hr' fun _ hg => ?_
  exact ⟨subset_closure ⟨b,hg.1.symm⟩,hg.2.2.1⟩

private theorem zero_graph_image (hm : MainEvidence S)
    (P : Submodule ℝ (OX S)) (Q : Submodule ℝ (OY S))
    (hp : (P : Set (OX S)) = closure (range (old S 1 S.order)))
    (hq : (Q : Set (OY S)) = closure (OldTargets S))
    (IX : P ≃ₗᵢ[ℝ] actualGraphSource S) (IY : Q ≃ₗᵢ[ℝ] actualGraphTarget S)
    (hX : ∀ x : P, SourceMatch S hm x.val (IX x).val)
    (hY : ∀ y : Q, ∀ r₀ r₂, OldRead S y.val r₀ r₂ ↔ RevRead S (IY y).val r₀ r₂) :
    OldGraph S 0 =
      (fun v : actualGraphSource S × actualGraphTarget S =>
        ((IX.symm v.1).val,(IY.symm v.2).val)) ''
      ((fun v : actualGraphSource S × actualGraphTarget S => (v.1.val,v.2.val)) ⁻¹'
        RevGraph S 0) := by
  exact core_image P Q (actualGraphSource S) (actualGraphTarget S)
    IX IY (OldGraph S 0) (RevGraph S 0) (core_domain S P Q hp hq)
    (fun x y => ⟨send_core S hm x.val y.val (IX x).val (IY y) (hX x) (hY y),
      receive_core S hm x.val y.val (IX x).val (IY y) (hX x) (hY y)
        (show y.val ∈ closure (OldTargets S) by rw [← hq]; exact y.property)⟩)

end

theorem zero_index_transfer :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
      (S : ASDSetup.Raw.{u} d ν ω₀),
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
    letI : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
      S.adjoint.fiberBundle
    letI : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
      S.adjoint.vectorBundle
    letI : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
    (∃ D : actualGraphSource S →L[ℝ] actualGraphTarget S,
      actualGraphRealizes S 0 D ∧ D.IsFredholm ∧ D.index = 1) →
    MainEvidence S →
    ∀ (P : Submodule ℝ (OX S)) (Q : Submodule ℝ (OY S)),
      (P : Set (OX S)) = closure (range (old S 1 S.order)) →
      (Q : Set (OY S)) = closure (OldTargets S) →
      ∃ D : P →L[ℝ] Q, OldRealizes S 0 P Q D ∧ D.IsFredholm ∧ D.index = 1 := by
  intro K d ν ω₀ S h hm P Q hp hq
  obtain ⟨D',hD',hf,hi⟩ := h
  obtain ⟨IX,hX⟩ := source_isometry S hm P hp hD'.1
  obtain ⟨IY,hY⟩ := target_isometry S hm Q hq hD'.2.1
  have he := zero_graph_image S hm P Q hp hq IX IY hX hY
  have hcp : IsClosed (P : Set (OX S)) := by rw [hp]; exact isClosed_closure
  have hcq : IsClosed (Q : Set (OY S)) := by rw [hq]; exact isClosed_closure
  obtain ⟨D,hD,hfD,hidx⟩ := graph_down P Q (actualGraphSource S) (actualGraphTarget S)
    D' IX IY (OldGraph S 0) (RevGraph S 0) hcp hcq he hD'.2.2.2.2 hf
  exact ⟨D,⟨hp,hq,hcp,hcq,hD⟩,hfD,hidx.trans hi⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
      (S : ASDSetup.Raw.{u} d ν ω₀),
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
    letI : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
      S.adjoint.fiberBundle
    letI : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
      S.adjoint.vectorBundle
    letI : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
    (∃ D : actualGraphSource S →L[ℝ] actualGraphTarget S,
      actualGraphRealizes S 0 D ∧ D.IsFredholm ∧ D.index = 1) →
    MainEvidence S →
    ∀ (P : Submodule ℝ (OX S)) (Q : Submodule ℝ (OY S)),
      (P : Set (OX S)) = closure (range (old S 1 S.order)) →
      (Q : Set (OY S)) = closure (OldTargets S) →
      ∃ D : P →L[ℝ] Q, OldRealizes S 0 P Q D ∧ D.IsFredholm ∧ D.index = 1 := zero_index_transfer.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheClosedPhysicalGraphCarriesTheSectionIndex
