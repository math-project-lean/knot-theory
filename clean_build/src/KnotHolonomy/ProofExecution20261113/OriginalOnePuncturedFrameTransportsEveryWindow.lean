import KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall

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
open private Partition Partition.U spin δ unitarity mul_sm star_sm spin_sm spin_grad
  spin_mul unspin δ_germ δ_mul from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Fam from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
open private ball_complement_of_subspace_is_path_connected from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow

section

private abbrev E := EuclideanSpace ℝ (Fin 3)
variable {K : Representative} {U : Set (Complement K)} {B : Raw K}

private theorem punctured (L : E →ₗ[ℝ] ℂ) (hs : Surjective L) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : E) r ∩ {z | L z ≠ 0}) := by
  have hdim : 1 < Module.rank ℝ (E ⧸ L.ker) := by
    rw [(L.quotKerEquivOfSurjective hs).rank_eq,← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  exact (ball_complement_of_subspace_is_path_connected L.ker hdim 0 L.ker.zero_mem r hr).isConnected.isPreconnected

private abbrev frameCov (A : Raw K) (c : Complement K → ℍ) : Raw K := D A c

private theorem zero_cov (c : Complement K → ℍ) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    D 0 c p v = mvfderiv (𝓡 3) c p v := by
  simp [D]

private structure Frame (U : Set (Complement K)) (B : Raw K) where
  D : Set E
  op : IsOpen D
  conn : IsPreconnected D
  «π» : E → Complement K
  maps : MapsTo «π» D U
  smooth : ∀ x ∈ D, ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ «π» x
  inv : ∀ x ∈ D, ∃ s : Complement K → E, Smooth s («π» x) ∧
    «π» ∘ s =ᶠ[𝓝 («π» x)] id ∧ s ∘ «π» =ᶠ[𝓝 x] id
  G : E → ℍ
  unit : ∀ x ∈ D, ‖G x‖ = 1
  gs : ∀ x ∈ D, ContDiffAt ℝ ∞ G x
  deriv : ∀ x ∈ D, ∀ v : E, fderiv ℝ G x v =
    G x * B («π» x) (mfderiv 𝓘(ℝ,E) (𝓡 3) «π» x v)

section
variable (F : Frame U B)

private theorem Frame.pullback (s : Complement K → E) (p : Complement K)
    (hs : Smooth s p) (hx : s p ∈ F.D) (he : F.π ∘ s =ᶠ[𝓝 p] id) :
    Smooth (F.G ∘ s) p ∧ (∀ᶠ q in 𝓝 p, ‖(F.G ∘ s) q‖ = 1) ∧
      ∀ v, δ 0 B (F.G ∘ s) p v = 0 := by
  have hG := (F.gs _ hx).contMDiffAt
  refine ⟨hG.comp p hs, ?_, ?_⟩
  · filter_upwards [hs.continuousAt.eventually (F.op.mem_nhds hx :
      ∀ᶠ z in 𝓝 (s p), z ∈ F.D)] with q hq
    exact F.unit _ hq
  · intro v
    have hsd := hs.mdifferentiableAt (by simp)
    have hπ := (F.smooth _ hx).mdifferentiableAt (by simp)
    have hv : B (F.π (s p)) (mfderiv 𝓘(ℝ,E) (𝓡 3) F.π (s p)
        (mfderiv (𝓡 3) 𝓘(ℝ,E) s p v)) = B p v := by
      change B ((F.π ∘ s) p) (((mfderiv 𝓘(ℝ,E) (𝓡 3) F.π (s p)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ,E) s p)) v) = B p v
      rw [← mfderiv_comp p hπ hsd,he.mfderiv_eq,mfderiv_id]
      change B ((F.π ∘ s) p) (tangentSpaceCast (𝓡 3) p ((F.π ∘ s) p) v) = B p v
      exact congrArg (fun q => B q (tangentSpaceCast (𝓡 3) p q v)) he.eq_of_nhds
    unfold δ
    rw [mvfderiv_comp_apply p (hG.mdifferentiableAt (by simp)) hsd v,mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply,F.deriv _ hx]
    change F.G (s p) * B (F.π (s p)) (mfderiv 𝓘(ℝ,E) (𝓡 3) F.π (s p)
      (mfderiv (𝓡 3) 𝓘(ℝ,E) s p v)) + 0 * F.G (s p) - F.G (s p) * B p v = 0
    rw [hv,zero_mul,add_zero,sub_self]

/-- A right-parallel field gives the left-parallel frame transition
    from any fixed origin. No differentiation of star is needed. -/
private theorem left_step {g : Complement K → ℍ} {p : Complement K} (z : ℍ)
    (hs : Smooth g p) (hu : ∀ᶠ q in 𝓝 p, ‖g q‖ = 1)
    (hd : ∀ v, δ 0 B g p v = 0) :
    Smooth (fun q => star (g q) * z) p ∧
      ∀ v, δ B 0 (fun q => star (g q) * z) p v = 0 := by
  let L := fun q => star (g q) * z
  have hl : Smooth L p := mul_sm (star_sm hs) contMDiffAt_const
  have he : (fun q => g q * L q) =ᶠ[𝓝 p] fun _ => z := by
    filter_upwards [hu] with q hq
    dsimp only [L]
    rw [← mul_assoc,(unitarity hq).2,one_mul]
  refine ⟨hl,?_⟩
  intro v
  have h0 : δ (0 : Raw K) 0 (fun _ => z) p v = 0 := by simp [δ,mvfderiv_const]
  have h := δ_germ 0 0 he v
  rw [δ_mul 0 B 0 hs hl,hd,h0,zero_mul,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (norm_pos_iff.mp (by rw [hu.self_of_nhds]; norm_num))

private theorem Frame.step (s : Complement K → E) (p : Complement K)
    (hs : Smooth s p) (hx : s p ∈ F.D) (he : F.π ∘ s =ᶠ[𝓝 p] id)
    (z : ℍ) (a : Complement K → ℍ)
    (ha : a =ᶠ[𝓝 p] fun q => star (F.G (s q)) * z) :
    Smooth a p ∧ ∀ v, δ B 0 a p v = 0 := by
  obtain ⟨hg,hu,hd⟩ := F.pullback s p hs hx he
  obtain ⟨ht,ht'⟩ := left_step z hg hu hd
  exact ⟨ht.congr_of_eventuallyEq ha,fun v => (δ_germ _ _ ha v).trans (ht' v)⟩

private theorem Frame.transport (c : Complement K → ℍ)
    (hc : ∀ q ∈ U, Smooth c q ∧ ∀ v, frameCov B c q v = 0)
    (x y : E) (hx : x ∈ F.D) (hy : y ∈ F.D) :
    c (F.π x) = spin (star (F.G x) * F.G y) (c (F.π y)) := by
  let J := fun z => spin (F.G z) (c (F.π z))
  have hj (z) (hz : z ∈ F.D) : DifferentiableAt ℝ J z ∧ fderiv ℝ J z = 0 := by
    obtain ⟨s,hs,hr,hl⟩ := F.inv z hz
    have hsz : s (F.π z) ∈ F.D := by
      change (s ∘ F.π) z ∈ F.D
      rw [hl.eq_of_nhds]
      exact hz
    obtain ⟨hg,hu,hd⟩ := F.pullback s (F.π z) hs hsz hr
    let W := fun p => spin ((F.G ∘ s) p) (c p)
    obtain ⟨hcs,hcd⟩ := hc _ (F.maps hz)
    have hw : Smooth W (F.π z) := spin_sm hg hcs
    have hdw (v) : mvfderiv (𝓡 3) W (F.π z) v = 0 := by
      have h := spin_grad (0 : Raw K) B hg hcs hu v (hd v)
      rw [zero_cov] at h
      exact h.trans ((congrArg (spin ((F.G ∘ s) (F.π z))) (hcd v)).trans (by simp [spin]))
    have he : J =ᶠ[𝓝 z] W ∘ F.π := by
      filter_upwards [hl] with z' hz'
      change s (F.π z') = z' at hz'
      simp only [J,W,comp_apply,hz']
    have hπ := (F.smooth z hz).mdifferentiableAt (by simp)
    have hwm := hw.mdifferentiableAt (by simp)
    refine ⟨(mdifferentiableAt_iff_differentiableAt.mp (hwm.comp z hπ)).congr_of_eventuallyEq he,?_⟩
    rw [he.fderiv_eq]
    apply ContinuousLinearMap.ext
    intro v
    have hv := mvfderiv_comp_apply z hwm hπ v
    rw [mvfderiv_eq_fderiv,hdw] at hv
    exact hv
  have hJ : J x = J y :=
    F.op.is_const_of_fderiv_eq_zero F.conn (fun z hz => (hj z hz).1.differentiableWithinAt)
      (fun {z} hz => (hj z hz).2) hx hy
  rw [spin_mul]
  exact (unspin (F.unit x hx) _).symm.trans (congrArg (spin (star (F.G x))) hJ)

end

end

section

universe u₁ v₁

variable {K : Representative} {I : Type u₁} {S : Type v₁} [Fintype I]
    {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}

private structure Window (F : ∀ i, Frame (Partition.U P i) (B i)) where
  i : I
  j : I
  W : Set E
  op : IsOpen W
  pin : E
  hpin : pin ∈ W
  «π» : E → Complement K
  inv : ∀ x ∈ W, ∃ s : Complement K → E,
    Smooth s («π» x) ∧ s («π» x) = x ∧ «π» ∘ s =ᶠ[𝓝 («π» x)] id
  L : E → E
  R : E → E
  lm : MapsTo L W (F i).D
  rm : MapsTo R W (F j).D
  ls : ∀ x ∈ W, ContDiffAt ℝ ∞ L x
  rs : ∀ x ∈ W, ContDiffAt ℝ ∞ R x
  leq : ∀ x ∈ W, (F i).π (L x) = «π» x
  req : ∀ x ∈ W, (F j).π (R x) = «π» x

namespace Window

variable (w : Window F)

private def a (x : E) := star ((F w.i).G (w.L x)) * (F w.i).G (w.L w.pin)
private def b (x : E) := star ((F w.j).G (w.R x)) * (F w.j).G (w.R w.pin)

private theorem left (x : E) (hx : x ∈ w.W) : w.π x ∈ Partition.U P w.i := by
  rw [← w.leq x hx]
  exact (F w.i).maps (w.lm hx)

private theorem right (x : E) (hx : x ∈ w.W) : w.π x ∈ Partition.U P w.j := by
  rw [← w.req x hx]
  exact (F w.j).maps (w.rm hx)

private theorem ha (x : E) (hx : x ∈ w.W) : ‖w.a x‖ = 1 := by
  rw [a,norm_mul,norm_star,(F w.i).unit _ (w.lm hx),(F w.i).unit _ (w.lm w.hpin),one_mul]

private theorem hb (x : E) (hx : x ∈ w.W) : ‖w.b x‖ = 1 := by
  rw [b,norm_mul,norm_star,(F w.j).unit _ (w.rm hx),(F w.j).unit _ (w.rm w.hpin),one_mul]

private theorem step (x : E) (s : Complement K → E)
    (hs : Smooth s (w.π x)) (hw : s (w.π x) ∈ w.W) (he : w.π ∘ s =ᶠ[𝓝 (w.π x)] id) :
    Smooth (w.a ∘ s) (w.π x) ∧ Smooth (w.b ∘ s) (w.π x) ∧
      (∀ v, δ (B w.i) 0 (w.a ∘ s) (w.π x) v = 0) ∧
      (∀ v, δ (B w.j) 0 (w.b ∘ s) (w.π x) v = 0) := by
  have hg : ∀ᶠ q in 𝓝 (w.π x), s q ∈ w.W :=
    hs.continuousAt.eventually (w.op.mem_nhds hw : ∀ᶠ z in 𝓝 (s (w.π x)), z ∈ w.W)
  have hl : (F w.i).π ∘ (w.L ∘ s) =ᶠ[𝓝 (w.π x)] id := by
    filter_upwards [hg,he] with q hq heq
    exact (w.leq _ hq).trans heq
  have hr : (F w.j).π ∘ (w.R ∘ s) =ᶠ[𝓝 (w.π x)] id := by
    filter_upwards [hg,he] with q hq heq
    exact (w.req _ hq).trans heq
  obtain ⟨hs₁,hd₁⟩ := (F w.i).step (w.L ∘ s) _
    ((w.ls _ hw).contMDiffAt.comp _ hs) (w.lm hw) hl ((F w.i).G (w.L w.pin))
    (w.a ∘ s) (EventuallyEq.rfl)
  obtain ⟨hs₂,hd₂⟩ := (F w.j).step (w.R ∘ s) _
    ((w.rs _ hw).contMDiffAt.comp _ hs) (w.rm hw) hr ((F w.j).G (w.R w.pin))
    (w.b ∘ s) (EventuallyEq.rfl)
  exact ⟨hs₁,hs₂,hd₁,hd₂⟩

private theorem transport (c : Fam K I)
    (hc : ∀ i p, p ∈ Partition.U P i → Smooth (c i) p ∧ ∀ v, D (B i) (c i) p v = 0)
    (x : E) (hx : x ∈ w.W) :
    c w.i (w.π x) = spin (w.a x) (c w.i (w.π w.pin)) ∧
    c w.j (w.π x) = spin (w.b x) (c w.j (w.π w.pin)) := by
  constructor
  · rw [← w.leq x hx,← w.leq w.pin w.hpin]
    exact (F w.i).transport (c w.i) (hc w.i) _ _ (w.lm hx) (w.lm w.hpin)
  · rw [← w.req x hx,← w.req w.pin w.hpin]
    exact (F w.j).transport (c w.j) (hc w.j) _ _ (w.rm hx) (w.rm w.hpin)

end Window

private abbrev Tags (w : S → Window F) := Σ s : S, {x : E // x ∈ (w s).W}

private def Covers (w : S → Window F) :=
  ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
    ∃ s, (w s).i = i ∧ (w s).j = j ∧ ∃ x ∈ (w s).W, (w s).π x = p

end

theorem transported_frame :
    (∀ (L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℂ), Surjective L → ∀ r : ℝ, 0 < r →
      IsPreconnected (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) r ∩ {z | L z ≠ 0})) ∧
    ∀ (K : Representative) (U : Set (Complement K)) (B : Raw K)
      (Ω : Set (EuclideanSpace ℝ (Fin 3))), IsOpen Ω → IsPreconnected Ω →
    ∀ (π₀ : (EuclideanSpace ℝ (Fin 3)) → Complement K), MapsTo π₀ Ω U →
      (∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ,(EuclideanSpace ℝ (Fin 3))) (𝓡 3) ∞ π₀ x) →
      (∀ x ∈ Ω, ∃ s : Complement K → (EuclideanSpace ℝ (Fin 3)), Smooth s (π₀ x) ∧
        π₀ ∘ s =ᶠ[𝓝 (π₀ x)] id ∧ s ∘ π₀ =ᶠ[𝓝 x] id) →
    ∀ (G : (EuclideanSpace ℝ (Fin 3)) → ℍ), (∀ x ∈ Ω, ‖G x‖ = 1) →
      (∀ x ∈ Ω, ContDiffAt ℝ ∞ G x) →
      (∀ x ∈ Ω, ∀ v : (EuclideanSpace ℝ (Fin 3)), fderiv ℝ G x v =
        G x * B (π₀ x) (mfderiv 𝓘(ℝ,(EuclideanSpace ℝ (Fin 3))) (𝓡 3) π₀ x v)) →
    (∀ (c : Complement K → ℍ),
      (∀ q ∈ U, Smooth c q ∧ ∀ v, D B c q v = 0) →
      ∀ x y, x ∈ Ω → y ∈ Ω → c (π₀ x) = spin (star (G x) * G y) (c (π₀ y))) ∧
    (∀ (s : Complement K → (EuclideanSpace ℝ (Fin 3))) (p : Complement K), Smooth s p →
      s p ∈ Ω → π₀ ∘ s =ᶠ[𝓝 p] id →
      ∀ (z : ℍ) (a₀ : Complement K → ℍ),
        a₀ =ᶠ[𝓝 p] (fun q => star (G (s q)) * z) →
        Smooth a₀ p ∧ ∀ v, δ B 0 a₀ p v = 0) := by
  refine ⟨punctured, ?_⟩
  intro K U B Ω op conn π₀ maps smooth inv G unit gs deriv
  let F : Frame U B := ⟨Ω,op,conn,π₀,maps,smooth,inv,G,unit,gs,deriv⟩
  exact ⟨Frame.transport F, Frame.step F⟩

private theorem checkedExpected :
  (∀ (L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℂ), Surjective L → ∀ r : ℝ, 0 < r →
      IsPreconnected (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) r ∩ {z | L z ≠ 0})) ∧
    ∀ (K : Representative) (U : Set (Complement K)) (B : Raw K)
      (Ω : Set (EuclideanSpace ℝ (Fin 3))), IsOpen Ω → IsPreconnected Ω →
    ∀ (π₀ : (EuclideanSpace ℝ (Fin 3)) → Complement K), MapsTo π₀ Ω U →
      (∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ,(EuclideanSpace ℝ (Fin 3))) (𝓡 3) ∞ π₀ x) →
      (∀ x ∈ Ω, ∃ s : Complement K → (EuclideanSpace ℝ (Fin 3)), Smooth s (π₀ x) ∧
        π₀ ∘ s =ᶠ[𝓝 (π₀ x)] id ∧ s ∘ π₀ =ᶠ[𝓝 x] id) →
    ∀ (G : (EuclideanSpace ℝ (Fin 3)) → ℍ), (∀ x ∈ Ω, ‖G x‖ = 1) →
      (∀ x ∈ Ω, ContDiffAt ℝ ∞ G x) →
      (∀ x ∈ Ω, ∀ v : (EuclideanSpace ℝ (Fin 3)), fderiv ℝ G x v =
        G x * B (π₀ x) (mfderiv 𝓘(ℝ,(EuclideanSpace ℝ (Fin 3))) (𝓡 3) π₀ x v)) →
    (∀ (c : Complement K → ℍ),
      (∀ q ∈ U, Smooth c q ∧ ∀ v, D B c q v = 0) →
      ∀ x y, x ∈ Ω → y ∈ Ω → c (π₀ x) = spin (star (G x) * G y) (c (π₀ y))) ∧
    (∀ (s : Complement K → (EuclideanSpace ℝ (Fin 3))) (p : Complement K), Smooth s p →
      s p ∈ Ω → π₀ ∘ s =ᶠ[𝓝 p] id →
      ∀ (z : ℍ) (a₀ : Complement K → ℍ),
        a₀ =ᶠ[𝓝 p] (fun q => star (G (s q)) * z) →
        Smooth a₀ p ∧ ∀ v, δ B 0 a₀ p v = 0) := transported_frame

end KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
