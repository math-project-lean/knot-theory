import KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrorsIndependent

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
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open private Raw Smooth D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U spin δ unitarity spin_norm mul_sm star_sm δ_mul δ_germ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Fam Pair UnitFam Model Jump Split Near Split.regular Split.comp from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump

namespace KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel

universe u v w

variable {K : Representative} {I : Type u} {S : Type v} {T : Type w} [Fintype I]
    {P : Partition K I} {B : I → Raw K}

private structure Pins (P : Partition K I) (B : I → Raw K) (S : Type v) (T : Type w) where
  l : T → I
  r : T → I
  y : T → Complement K
  left : ∀ t, y t ∈ Partition.U P (l t)
  right : ∀ t, y t ∈ Partition.U P (r t)
  cover : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ∃ t, l t = i ∧ r t = j ∧ y t = p
  label : T → S
  root : S → T
  a : T → ℍ
  b : T → ℍ
  ua : ∀ t, ‖a t‖ = 1
  ub : ∀ t, ‖b t‖ = 1
  inverse : ∀ t, ∃ σ : Complement K → T,
    (∀ᶠ q in 𝓝 (y t), l (σ q) = l t ∧ r (σ q) = r t ∧ y (σ q) = q ∧
      label (σ q) = label t) ∧
    Smooth (a ∘ σ) (y t) ∧ Smooth (b ∘ σ) (y t) ∧
    (∀ v, δ (B (l t)) 0 (a ∘ σ) (y t) v = 0) ∧
    (∀ v, δ (B (r t)) 0 (b ∘ σ) (y t) v = 0)
  transport : ∀ c : Fam K I,
    (∀ i p, p ∈ Partition.U P i → Smooth (c i) p ∧ ∀ v, D (B i) (c i) p v = 0) →
    ∀ t, let w := root (label t)
         c (l t) (y t) = spin (a t) (c (l w) (y w)) ∧
         c (r t) (y t) = spin (b t) (c (r w) (y w))

private def twist (a b : ℍ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun z := a * z * star b
  invFun z := star a * z * b
  left_inv z := by
    calc
      _ = (star a * a) * z * (star b * b) := by simp only [mul_assoc]
      _ = _ := by rw [(unitarity ha).1,(unitarity hb).1,one_mul,mul_one]
  right_inv z := by
    calc
      _ = (a * star a) * z * (b * star b) := by simp only [mul_assoc]
      _ = _ := by rw [(unitarity ha).2,(unitarity hb).2,one_mul,mul_one]
  map_add' x y := by simp only [mul_add,add_mul]
  map_smul' r x := by simp
  norm_map' x := by simp [norm_mul,ha,hb]

private theorem bilateral (A B : Raw K) (F a b : Complement K → ℍ) (z : ℍ)
    (p : Complement K) (ha : Smooth a p) (hb : Smooth b p)
    (hu : ∀ᶠ q in 𝓝 p, ‖b q‖ = 1)
    (he : F =ᶠ[𝓝 p] fun q => a q * z * star (b q))
    (hda : ∀ v, δ A 0 a p v = 0) (hdb : ∀ v, δ B 0 b p v = 0) :
    Smooth F p ∧ ∀ v, δ A B F p v = 0 := by
  have hz : Smooth (fun _ : Complement K => z) p := contMDiffAt_const
  have hs : Smooth F p :=
    (mul_sm (mul_sm ha hz) (star_sm hb)).congr_of_eventuallyEq he
  have he' : (fun q => F q * b q) =ᶠ[𝓝 p] fun q => a q * z := by
    filter_upwards [he,hu] with q hq huq
    rw [hq,mul_assoc _ (star (b q)),(unitarity huq).1,mul_one]
  refine ⟨hs,?_⟩
  intro v
  have h := δ_germ A 0 he' v
  have h0 : δ (0 : Raw K) 0 (fun _ => z) p v = 0 := by simp [δ,mvfderiv_const]
  rw [δ_mul A B 0 hs hb,δ_mul A 0 0 ha hz] at h
  simp only [hda,hdb,h0,mul_zero,zero_mul,add_zero] at h
  have h' : δ A B F p v * b p * star (b p) = 0 * star (b p) :=
    congrArg (fun x => x * star (b p)) h
  rw [mul_assoc,(unitarity hu.self_of_nhds).2,mul_one,zero_mul] at h'
  exact h'

namespace Pins

variable (R : Pins P B S T)

private def triple (t u v : T) : Prop :=
  R.l t = R.l v ∧ R.r t = R.l u ∧ R.r u = R.r v ∧ R.y t = R.y u ∧ R.y t = R.y v

private def W (s : S) : Set T := {t | R.label t = s}

private def L (_ : S) (t : T) := twist (R.a t) (R.b t) (R.ua t) (R.ub t)

private abbrev Vertex (P : Partition K I) := {v : I × Complement K // v.2 ∈ Partition.U P v.1}

private def src (t : T) : Vertex P := ⟨(R.l t,R.y t),R.left t⟩
private def dst (t : T) : Vertex P := ⟨(R.r t,R.y t),R.right t⟩

private theorem endpoints (t u v : T) (h : R.triple t u v) :
    R.src t = R.src v ∧ R.dst t = R.src u ∧ R.dst u = R.dst v := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  exact ⟨Subtype.ext (Prod.ext h1 h5),Subtype.ext (Prod.ext h2 h4),
    Subtype.ext (Prod.ext h3 (h4.symm.trans h5))⟩

private def validOn (h : T → ℍ) : Prop :=
  (∀ t, ‖h t‖ = 1) ∧ ∀ t u v, R.triple t u v → h t * h u = h v

private def exactOn (h : T → ℍ) : Prop :=
  R.validOn h ∧ ∀ s, ∀ t ∈ R.W s, h t = R.L s t (h (R.root s))

private def closed (H X : T → ℍ) : Prop :=
  (∀ t, (X t).re = 0) ∧
  (∀ t u v, R.triple t u v → X t + spin (H t) (X u) = X v) ∧
  (∀ s, ∀ t ∈ R.W s, X t = spin (R.a t) (X (R.root s)))

private def primitiveOn (H X : T → ℍ) (z : Vertex P → ℍ) : Prop :=
  (∀ v, (z v).re = 0) ∧
  (∀ t, z (R.src t) - spin (H t) (z (R.dst t)) = X t) ∧
  (∀ s, ∀ t ∈ R.W s,
    z (R.src t) = spin (R.a t) (z (R.src (R.root s))) ∧
    z (R.dst t) = spin (R.b t) (z (R.dst (R.root s))))

private def tag (F : Pair K I) (t : T) := F (R.l t) (R.r t) (R.y t)

private def transition (g : Fam K I) (t : T) := g (R.l t) (R.y t) * star (g (R.r t) (R.y t))

private theorem valid (g : Fam K I) (hg : UnitFam P g) : R.validOn (R.transition g) := by
  constructor
  · intro t
    rw [transition,norm_mul,norm_star,(hg _ _ (R.left t)).2,(hg _ _ (R.right t)).2,one_mul]
  · intro t u v h
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    unfold transition
    rw [← h4,← h5,← h1,← h2,h3]
    have hn := (hg _ _ (R.right t)).2
    calc
      _ = g (R.l t) (R.y t) * (star (g (R.r t) (R.y t)) * g (R.r t) (R.y t)) *
          star (g (R.r v) (R.y t)) := by simp only [mul_assoc]
      _ = _ := by rw [(unitarity hn).1,mul_one]

/-- For two lifts of the same ordinary arrow, append ONE arbitrary
    diagonal arrow, first with output t and then with output v.
    Both outputs are forced to coincide without assuming descent. -/
private theorem descend (F : T → ℍ)
    (h : ∀ t u v w, R.triple t u v → R.triple t u w → F v = F w) :
    ∃ G : Pair K I, R.tag G = F := by
  classical
  let D (i j : I) (p : Complement K) (t : T) := R.l t = i ∧ R.r t = j ∧ R.y t = p
  let G : Pair K I := fun i j p =>
    if e : ∃ t, D i j p t then F (Classical.choose e) else 0
  refine ⟨G, ?_⟩
  funext t
  have he : ∃ v, D (R.l t) (R.r t) (R.y t) v := ⟨t,rfl,rfl,rfl⟩
  obtain ⟨v1,v2,v3⟩ := Classical.choose_spec he
  obtain ⟨u,u1,u2,u3⟩ := R.cover _ _ _ (R.right t) (R.right t)
  unfold tag G
  split
  · exact h t u (Classical.choose he) t ⟨v1.symm,u1.symm,u2.trans v2.symm,u3.symm,v3.symm⟩
      ⟨rfl,u1.symm,u2,u3.symm,rfl⟩
  · contradiction

private theorem descend_H (H : T → ℍ) (h : R.exactOn H) :
    ∃ G : Pair K I, R.tag G = H :=
  R.descend H (fun t u v w hv hw => (h.1.2 t u v hv).symm.trans (h.1.2 t u w hw))

private theorem descend_X (H X : T → ℍ) (h : R.closed H X) :
    ∃ G : Pair K I, R.tag G = X :=
  R.descend X (fun t u v w hv hw => (h.2.1 t u v hv).symm.trans (h.2.1 t u w hw))

private theorem model (H : Pair K I) (h : R.exactOn (R.tag H)) : Model P B H := by
  constructor
  · intro i j p hi hj
    obtain ⟨t,rfl,rfl,rfl⟩ := R.cover i j p hi hj
    obtain ⟨σ,hσ,ha,hb,hda,hdb⟩ := R.inverse t
    let z := R.tag H (R.root (R.label t))
    have he : H (R.l t) (R.r t) =ᶠ[𝓝 (R.y t)]
        fun q => (R.a ∘ σ) q * z * star ((R.b ∘ σ) q) := by
      filter_upwards [hσ] with q hq
      have hw := h.2 (R.label t) (σ q) hq.2.2.2
      change H (R.l (σ q)) (R.r (σ q)) (R.y (σ q)) = R.a (σ q) * z * star (R.b (σ q)) at hw
      rw [hq.1,hq.2.1,hq.2.2.1] at hw
      exact hw
    have hr := bilateral _ _ _ _ _ z _ ha hb (Eventually.of_forall fun q => R.ub (σ q))
      he hda hdb
    exact ⟨hr.1,h.1.1 t,hr.2⟩
  · intro i j k p hi hj hk
    obtain ⟨t,t1,t2,t3⟩ := R.cover i j p hi hj
    obtain ⟨u,u1,u2,u3⟩ := R.cover j k p hj hk
    obtain ⟨v,v1,v2,v3⟩ := R.cover i k p hi hk
    have ht : R.triple t u v := ⟨t1.trans v1.symm,t2.trans u1.symm,u2.trans v2.symm,
      t3.trans u3.symm,t3.trans v3.symm⟩
    simpa only [tag,t1,t2,t3,u1,u2,u3,v1,v2,v3] using h.1.2 t u v ht

private theorem jump (H X : Pair K I) (h : R.closed (R.tag H) (R.tag X)) :
    Jump P B H X := by
  constructor
  · intro i j p hi hj
    obtain ⟨t,rfl,rfl,rfl⟩ := R.cover i j p hi hj
    obtain ⟨σ,hσ,ha,_,hda,_⟩ := R.inverse t
    let z := R.tag X (R.root (R.label t))
    have he : X (R.l t) (R.r t) =ᶠ[𝓝 (R.y t)]
        fun q => (R.a ∘ σ) q * z * star ((R.a ∘ σ) q) := by
      filter_upwards [hσ] with q hq
      have hw := h.2.2 (R.label t) (σ q) hq.2.2.2
      change X (R.l (σ q)) (R.r (σ q)) (R.y (σ q)) = R.a (σ q) * z * star (R.a (σ q)) at hw
      rw [hq.1,hq.2.1,hq.2.2.1] at hw
      exact hw
    have hr := bilateral _ _ _ _ _ z _ ha ha (Eventually.of_forall fun q => R.ua (σ q))
      he hda hda
    exact ⟨hr.1,h.1 t,hr.2⟩
  · intro i j k p hi hj hk
    obtain ⟨t,t1,t2,t3⟩ := R.cover i j p hi hj
    obtain ⟨u,u1,u2,u3⟩ := R.cover j k p hj hk
    obtain ⟨v,v1,v2,v3⟩ := R.cover i k p hi hk
    have ht : R.triple t u v := ⟨t1.trans v1.symm,t2.trans u1.symm,u2.trans v2.symm,
      t3.trans u3.symm,t3.trans v3.symm⟩
    simpa only [tag,t1,t2,t3,u1,u2,u3,v1,v2,v3] using h.2.1 t u v ht

private theorem bounded [Fintype S] (H X : Pair K I)
    (h : R.closed (R.tag H) (R.tag X)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ M := by
  refine ⟨∑ s, ‖R.tag X (R.root s)‖,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro i j p hi hj
  obtain ⟨t,rfl,rfl,rfl⟩ := R.cover i j p hi hj
  change ‖R.tag X t‖ ≤ _
  have he : R.tag X t = spin (R.a t) (R.tag X (R.root (R.label t))) := h.2.2 _ t rfl
  rw [he,spin_norm (R.ua t)]
  exact Finset.single_le_sum (f := fun s => ‖R.tag X (R.root s)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (R.label t))

private theorem primitive (H X : Pair K I) (c : Fam K I) (hc : Split P B H X c) :
    ∃ z, R.primitiveOn (R.tag H) (R.tag X) z := by
  let z : Vertex P → ℍ := fun v => c v.val.1 v.val.2
  refine ⟨z,fun v => (Split.regular hc _ _ v.property).2.1,
    fun t => Split.comp hc _ _ _ (R.left t) (R.right t),?_⟩
  intro s t ht
  change R.label t = s at ht
  subst s
  exact R.transport c (fun i p hp => ⟨(Split.regular hc i p hp).1,(Split.regular hc i p hp).2.2⟩) t

private theorem near (g : Fam K I) (H : Pair K I) (d : ℝ)
    (hc : ∀ t, ‖R.transition g t - R.tag H t‖ ≤ d) : Near P H g d := by
  intro i j p hi hj
  obtain ⟨t,rfl,rfl,rfl⟩ := R.cover i j p hi hj
  exact hc t

end Pins

private def osc (R : Pins P B S T) (g : Fam K I) (t : T) :=
  ‖R.transition g t - R.a t * R.transition g (R.root (R.label t)) * star (R.b t)‖

private theorem control [Fintype S] (R : Pins P B S T)
    (Adm : Fam K I → Prop) (hu : ∀ g, Adm g → UnitFam P g)
    (solve : ∀ H, Model P B H → ∀ g, Adm g → Near P H g (1/2) →
      ∀ X, Jump P B H X → ∀ M : ℝ, 0 ≤ M →
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ M) →
        ∃ c, Split P B H X c) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ g, Adm g → ∀ f : ℝ, 0 < f → f < ε → (∀ t, osc R g t ≤ f) →
      ∃ H, Model P B H ∧ Near P H g (C * f) ∧ Near P H g (1/2) := by
  let adm := fun h : T → ℍ => ∃ g, Adm g ∧ R.transition g = h
  have hv (h) (hh : adm h) : R.validOn h := by
    obtain ⟨g,hg,rfl⟩ := hh
    exact R.valid g (hu g hg)
  have hsolve (H) (hH : R.exactOn H)
      (hs : ∃ h, adm h ∧ ∀ t, ‖h t - H t‖ < 1/2)
      (X) (hX : R.closed H X) :
      ∃ z, R.primitiveOn H X z := by
    obtain ⟨F,rfl⟩ := R.descend_H H hH
    obtain ⟨Y,rfl⟩ := R.descend_X _ X hX
    obtain ⟨h,⟨g,hg,rfl⟩,hnear⟩ := hs
    have hn := R.near g F (1/2) (fun t => (hnear t).le)
    obtain ⟨M,hM,hb⟩ := R.bounded F Y hX
    obtain ⟨c,hc⟩ := solve F (R.model F hH) g hg hn Y (R.jump F Y hX) M hM hb
    exact R.primitive F Y c hc
  obtain ⟨ε,C,hε,hC,hst⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrorsIndependent.stable_from_closed
      R.root R.W (fun t => ⟨R.label t,rfl⟩) R.L R.triple adm
      R.src R.dst R.endpoints (fun _ => R.a) (fun _ => R.b)
      (fun _ t _ => R.ua t) (fun _ t _ => R.ub t) (fun _ _ _ _ => rfl) hv hsolve
  refine ⟨ε,C,hε,hC,?_⟩
  intro g hg f hf hf' hp
  have ho : ∀ s, ∀ t ∈ R.W s,
      ‖R.transition g t - R.L s t (R.transition g (R.root s))‖ ≤ f := by
    intro s t ht
    change R.label t = s at ht
    subst s
    exact hp t
  obtain ⟨H,hH,hb⟩ := hst _ ⟨g,hg,rfl⟩ f hf hf' ho
  obtain ⟨F,rfl⟩ := R.descend_H H hH
  exact ⟨F,R.model F hH,R.near g F _ (fun t => (hb t).1),
    R.near g F _ (fun t => (hb t).2.le)⟩

theorem lifted_control :
    ∀ {K : Representative} {I : Type u} [Fintype I] {S : Type v} [Fintype S] {T : Type w}
      {P : Partition K I} {B : I → Raw K}
      (l : T → I)
      (r : T → I)
      (y : T → Complement K)
      (left : ∀ t, y t ∈ Partition.U P (l t))
      (right : ∀ t, y t ∈ Partition.U P (r t))
      (cover : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ∃ t, l t = i ∧ r t = j ∧ y t = p)
      (label : T → S)
      (root : S → T)
      (a : T → ℍ)
      (b : T → ℍ)
      (ua : ∀ t, ‖a t‖ = 1)
      (ub : ∀ t, ‖b t‖ = 1)
      (inverse : ∀ t, ∃ σ : Complement K → T,
          (∀ᶠ q in 𝓝 (y t), l (σ q) = l t ∧ r (σ q) = r t ∧ y (σ q) = q ∧
            label (σ q) = label t) ∧
          Smooth (a ∘ σ) (y t) ∧ Smooth (b ∘ σ) (y t) ∧
          (∀ v, δ (B (l t)) 0 (a ∘ σ) (y t) v = 0) ∧
          (∀ v, δ (B (r t)) 0 (b ∘ σ) (y t) v = 0))
      (transport : ∀ c : Fam K I,
          (∀ i p, p ∈ Partition.U P i → Smooth (c i) p ∧ ∀ v, D (B i) (c i) p v = 0) →
          ∀ t, let w := root (label t)
               c (l t) (y t) = spin (a t) (c (l w) (y w)) ∧
               c (r t) (y t) = spin (b t) (c (r w) (y w)))
    (Adm : Fam K I → Prop) (hu : ∀ g, Adm g → UnitFam P g)
    (solve : ∀ H, Model P B H → ∀ g, Adm g → Near P H g (1/2) →
      ∀ X, Jump P B H X → ∀ M : ℝ, 0 ≤ M →
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ M) →
        ∃ c, Split P B H X c),
    let tr := fun (g : Fam K I) (t : T) => g (l t) (y t) * star (g (r t) (y t))
    let err := fun (g : Fam K I) (t : T) =>
      ‖tr g t - a t * tr g (root (label t)) * star (b t)‖
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ g, Adm g → ∀ f : ℝ, 0 < f → f < ε → (∀ t, err g t ≤ f) →
      ∃ H, Model P B H ∧ Near P H g (C * f) ∧ Near P H g (1/2) := by
  intro K I instI S instS T P B l r y left right cover label root a b ua ub inverse transport Adm hu solve tr err
  let R : Pins P B S T :=
    ⟨l,r,y,left,right,cover,label,root,a,b,ua,ub,inverse,transport⟩
  exact control R Adm hu solve

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I] {S : Type v} [Fintype S] {T : Type w}
      {P : Partition K I} {B : I → Raw K}
      (l : T → I)
      (r : T → I)
      (y : T → Complement K)
      (left : ∀ t, y t ∈ Partition.U P (l t))
      (right : ∀ t, y t ∈ Partition.U P (r t))
      (cover : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ∃ t, l t = i ∧ r t = j ∧ y t = p)
      (label : T → S)
      (root : S → T)
      (a : T → ℍ)
      (b : T → ℍ)
      (ua : ∀ t, ‖a t‖ = 1)
      (ub : ∀ t, ‖b t‖ = 1)
      (inverse : ∀ t, ∃ σ : Complement K → T,
          (∀ᶠ q in 𝓝 (y t), l (σ q) = l t ∧ r (σ q) = r t ∧ y (σ q) = q ∧
            label (σ q) = label t) ∧
          Smooth (a ∘ σ) (y t) ∧ Smooth (b ∘ σ) (y t) ∧
          (∀ v, δ (B (l t)) 0 (a ∘ σ) (y t) v = 0) ∧
          (∀ v, δ (B (r t)) 0 (b ∘ σ) (y t) v = 0))
      (transport : ∀ c : Fam K I,
          (∀ i p, p ∈ Partition.U P i → Smooth (c i) p ∧ ∀ v, D (B i) (c i) p v = 0) →
          ∀ t, let w := root (label t)
               c (l t) (y t) = spin (a t) (c (l w) (y w)) ∧
               c (r t) (y t) = spin (b t) (c (r w) (y w)))
    (Adm : Fam K I → Prop) (hu : ∀ g, Adm g → UnitFam P g)
    (solve : ∀ H, Model P B H → ∀ g, Adm g → Near P H g (1/2) →
      ∀ X, Jump P B H X → ∀ M : ℝ, 0 ≤ M →
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ M) →
        ∃ c, Split P B H X c),
    let tr := fun (g : Fam K I) (t : T) => g (l t) (y t) * star (g (r t) (y t))
    let err := fun (g : Fam K I) (t : T) =>
      ‖tr g t - a t * tr g (root (label t)) * star (b t)‖
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ g, Adm g → ∀ f : ℝ, 0 < f → f < ε → (∀ t, err g t ≤ f) →
      ∃ H, Model P B H ∧ Near P H g (C * f) ∧ Near P H g (1/2) := lifted_control.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
