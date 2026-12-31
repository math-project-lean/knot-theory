import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeNonlinearObstructionReduction
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeGlobalRegularity

universe u v w z s

def original_physical_relative_sep_gives_an_exact_inner_chart_and_bad_projectionExpected : Prop :=
∀ (Par : Type u) (X : Type v) (Y : Type w) (X₁ : Type z) (Y₀ : Type s)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀],
    ∀ (F : Par × X → Y) (O : Set (Par × X)) (z₀ : Par × X),
      IsOpen O → z₀ ∈ O → ContDiffOn ℝ ∞ F O → F z₀ = 0 →
    ∀ (Q₁ : X₁ →L[ℝ] Y₀) (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y)
      (iY : Y →L[ℝ] Y₀) (core : Submodule ℝ Y),
      Q₁.IsFredholm → Q.IsFredholm →
      Q.range = Q₁.range.comap iY.toLinearMap →
      Dense (iY '' (core : Set Y)) →
      HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ Par X) +
        Q.comp (ContinuousLinearMap.snd ℝ Par X)) z₀ →
      (∀ ψ : Y₀, ψ ∈ Q₁.rangeᗮ → ψ ≠ 0 →
        ∃ a : Par, inner ℝ ψ (iY (B a)) ≠ 0) →
    let regular := fun (p : Par) (x : X) =>
        Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x);
    ∃ (U Cap : Set (Par × X)) (V Bad : Set Par),
        IsOpen U ∧ z₀ ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
        IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
        Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧ ¬ regular p x} ∧
        Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad)

def original_inner_charts_supply_the_actual_countable_closed_parameter_cutoffsExpected : Prop :=
∀ (Par : Type u) (X : Type v) (Y : Type w)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par] [SecondCountableTopology Par]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (F : Par × X → Y) (O : Set (Par × X)) (Oₚ : Set Par),
      IsOpen Oₚ →
    let regular := fun (p : Par) (x : X) =>
        Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x);
    (∀ z₀ : Par × X, z₀ ∈ O → z₀.1 ∈ Oₚ → F z₀ = 0 →
      ∃ (U Cap : Set (Par × X)) (V Bad : Set Par),
        IsOpen U ∧ z₀ ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
        IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
        Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧ ¬ regular p x} ∧
        Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad)) →
    ∃ (V I Bad : ℕ → Set Par),
      (∀ j, IsOpen (V j) ∧ IsClosed (I j) ∧ I j ⊆ V j ∧
        Bad j ⊆ V j ∧ closure (Bad j) ∩ V j ⊆ Bad j ∧
        V j ⊆ closure (V j \ Bad j)) ∧
      ∀ p ∈ Oₚ, (p ∈ ⋃ j : ℕ, I j ∩ Bad j ↔
        ∃ x : X, (p,x) ∈ O ∧ F (p,x) = 0 ∧ ¬ regular p x)

def original_fixed_end_relative_sep_gives_the_exact_global_residual_regular_setExpected : Prop :=
∀ (Par : Type u) (X : Type v) (Y : Type w) (X₁ : Type z) (Y₀ : Type s)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀],
    ∀ [SecondCountableTopology Par] [SecondCountableTopology X],
    ∀ (F : Par × X → Y) (O : Set (Par × X)) (Oₚ : Set Par),
      IsOpen O → IsOpen Oₚ → (0 : Par) ∈ Oₚ → ContDiffOn ℝ ∞ F O →
      (∀ z₀ : Par × X, z₀ ∈ O → z₀.1 ∈ Oₚ → F z₀ = 0 →
        ∃ (Q₁ : X₁ →L[ℝ] Y₀) (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y)
          (iY : Y →L[ℝ] Y₀) (core : Submodule ℝ Y),
          Q₁.IsFredholm ∧ Q.IsFredholm ∧
      Q.range = Q₁.range.comap iY.toLinearMap ∧
      Dense (iY '' (core : Set Y)) ∧
      HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ Par X) +
        Q.comp (ContinuousLinearMap.snd ℝ Par X)) z₀ ∧
      (∀ ψ : Y₀, ψ ∈ Q₁.rangeᗮ → ψ ≠ 0 →
        ∃ a : Par, inner ℝ ψ (iY (B a)) ≠ 0)) →
    let regular := fun (p : Par) (x : X) =>
        Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x);
    ∃ G : Set Par,
      G = {p ∈ Oₚ | ∀ x : X, (p,x) ∈ O → F (p,x) = 0 → regular p x} ∧
      IsGδ G ∧ Oₚ ⊆ closure G ∧
      ∀ ε : ℝ, 0 < ε → ∃ p : ℕ → Par,
        Tendsto p atTop (nhds 0) ∧ ∀ j : ℕ, p j ∈ G ∧ ‖p j‖ < min (ε / 2) (1 / (j + 1 : ℝ))

/- The physical annihilator coordinates are used with their actual pairing,
rather than replacing physical SEP by an assumed abstract surjection. -/
private theorem physical_directions
    {Par X Y X₁ Y₀ : Type*}
    [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    (Q₁ : X₁ →L[ℝ] Y₀) (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y)
    (iY : Y →L[ℝ] Y₀) (core : Submodule ℝ Y)
    (hQ₁ : Q₁.IsFredholm) (hQ : Q.IsFredholm)
    (hrange : Q.range = Q₁.range.comap iY.toLinearMap)
    (hdense : Dense (iY '' (core : Set Y)))
    (hsep : ∀ ψ : Y₀, ψ ∈ Q₁.rangeᗮ → ψ ≠ 0 →
      ∃ a : Par, inner ℝ ψ (iY (B a)) ≠ 0) :
    ∃ (c : ℕ) (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
      (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
      (J : EuclideanSpace ℝ (Fin c) →L[ℝ] Par),
      ell.comp Q = 0 ∧ ell.comp S = ContinuousLinearMap.id ℝ _ ∧
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell ∧
      (∀ y, R y ∈ Q.kerᗮ) ∧
      (ell.comp B).comp J = ContinuousLinearMap.id ℝ _ := by
  classical
  obtain ⟨c,z,hz,hspan,ell,G,S,R,he,hker,hS,hG,hpos,hR,hdual,hproj⟩ :=
    OriginalASDHigherFredholmPhysicalCokernel.original_physical_l2_annihilator_gives_higher_gram_and_a_bounded_range_inverse
      X₁ Y₀ X Y Q₁ Q iY core hQ₁ hQ hrange hdense
  let C := EuclideanSpace ℝ (Fin c)
  have heQ : ell.comp Q = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : Q x ∈ ell.ker := by rw [hker]; exact ⟨x,rfl⟩
    exact hx
  have heS : ell.comp S = ContinuousLinearMap.id ℝ C := by
    apply ContinuousLinearMap.ext
    intro a
    exact (hS a).2
  have hQR : Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell := by
    apply ContinuousLinearMap.ext
    intro y
    exact (hR y).2
  have hsep' (a : C) (ha : a ≠ 0) :
      ∃ ξ ∈ (⊤ : Submodule ℝ Par), inner ℝ a (ell (B ξ)) ≠ 0 := by
    let ψ : Y₀ := ∑ i : Fin c, a i • z i
    have hψ : ψ ∈ Q₁.rangeᗮ := by
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      rw [← hspan]
      exact Submodule.subset_span (mem_range_self i)
    have hnψ : ψ ≠ 0 := by
      intro hh
      apply ha
      ext i
      have hi := hz.inner_right_fintype (fun j => a j) i
      rw [show (∑ j : Fin c, a j • z j) = 0 from hh] at hi
      simpa using hi.symm
    obtain ⟨ξ,hξ⟩ := hsep ψ hψ hnψ
    refine ⟨ξ,Submodule.mem_top,?_⟩
    have hid : inner ℝ ψ (iY (B ξ)) = inner ℝ a (ell (B ξ)) := by
      rw [PiLp.inner_apply]
      simp [ψ,sum_inner,real_inner_smul_left,he,mul_comm]
    exact hid ▸ hξ
  obtain ⟨ξ,J,hξ,hsum,hrel,hJ,T,hT,hTi⟩ :=
    OriginalASDRelativeNonlinearObstructionReduction.original_relative_asd_directions_supply_the_exact_finite_universal_inverse
      X Y Par c Q B ell S R ⊤ heQ heS hQR (fun y => (hR y).1) hsep'
  exact ⟨c,ell,S,R,J,heQ,heS,hQR,fun y => (hR y).1,hJ⟩

run_cmd Lean.logInfo "AGY27 CENTERED_CHART_BEGIN"

private theorem centered_chart
    {Par X Y : Type*}
    [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : Par × X → Y) (O : Set (Par × X))
    (hO : IsOpen O) (h0 : (0,0) ∈ O) (hF : ContDiffOn ℝ ∞ F O) (hF0 : F (0,0) = 0)
    (c : ℕ) (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y)
    (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
    (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
    (J : EuclideanSpace ℝ (Fin c) →L[ℝ] Par)
    (hQ : Q.IsFredholm) (heQ : ell.comp Q = 0)
    (heS : ell.comp S = ContinuousLinearMap.id ℝ _)
    (hQR : Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell)
    (hR : ∀ y, R y ∈ Q.kerᗮ)
    (hJ : (ell.comp B).comp J = ContinuousLinearMap.id ℝ _)
    (hDF : HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ Par X) +
      Q.comp (ContinuousLinearMap.snd ℝ Par X)) (0,0)) :
    ∃ (U Cap : Set (Par × X)) (V Bad : Set Par),
      IsOpen U ∧ (0,0) ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧ IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
      Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x)} ∧
      Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad) := by
  classical
  let C := EuclideanSpace ℝ (Fin c)
  let K := Q.ker
  let W := Q.kerᗮ
  let : CompleteSpace K := Q.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace W := Q.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  obtain ⟨hfin,U₁,Vw,σ,hU₁,hVw,h0U₁,h0Vw,hσmap,hσ0,hσ,hgraph,hDσ,hh,hDh,hreg,H,hH⟩ :=
    OriginalASDRelativeNonlinearObstructionReduction.original_gauge_fixed_asd_equation_has_its_exact_local_finite_obstruction_graph
      X Y Par c Q B ell S R hQ heQ heS hQR hR F O hO h0 hF hF0 hDF
  let : FiniteDimensional ℝ K := hfin
  let h : Par × K → C := fun p => ell (F (p.1,(p.2:X) + (σ p:X)))
  have hh0 : h (0,0) = 0 := by simp [h,hσ0,hF0]
  have hzero (p : Par × K) (hp : p ∈ U₁) :
      F (p.1,(p.2:X) + (σ p:X)) = 0 ↔ h p = 0 := by
    constructor
    · intro hz; simp [h,hz]
    · intro hz
      have hHz := (H ⟨p,hp,hz⟩).property.2.2
      rw [hH] at hHz
      exact hHz
  let L : Par →L[ℝ] C := ell.comp B
  let A := L.ker
  let : CompleteSpace A := L.isClosed_ker.isComplete.completeSpace_coe
  obtain ⟨e,he,hei⟩ := OriginalASDRelativeSardBaire.original_relative_right_inverse_splits_the_same_allowed_parameter_space
    Par c L J hJ
  let t : ((A × K) × C) →L[ℝ] Par × K :=
    (e.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ A K).comp (ContinuousLinearMap.fst ℝ (A × K) C)).prod
        (ContinuousLinearMap.snd ℝ (A × K) C))).prod
      ((ContinuousLinearMap.snd ℝ A K).comp (ContinuousLinearMap.fst ℝ (A × K) C))
  have ht (z : (A × K) × C) : t z = (e.symm (z.1.1,z.2),z.1.2) := rfl
  have hte (p : Par) (k : K) : t (((e p).1,k),(e p).2) = (p,k) := by
    rw [ht]
    change (e.symm (e p),k) = (p,k)
    rw [e.symm_apply_apply]
  let g : (A × K) × C → C := fun z => h (t z)
  let Ω := t ⁻¹' U₁
  have he0 : e.symm ((0:A),(0:C)) = 0 := e.symm.map_zero
  have hΩ : IsOpen Ω := hU₁.preimage t.continuous
  have ht0 : t (((0:A),(0:K)),(0:C)) = (0,0) := by rw [ht,he0]
  have h0Ω : ((0,0),0) ∈ Ω := by change t ((0,0),0) ∈ U₁; rw [ht0]; exact h0U₁
  have hg : ContDiffOn ℝ ∞ g Ω := hh.comp t.contDiff.contDiffOn (fun _ hz => hz)
  have hg0 : g ((0,0),0) = 0 := by change h (t ((0,0),0)) = 0; rw [ht0]; exact hh0
  have hDg : HasFDerivAt g ((ell.comp (B.comp (ContinuousLinearMap.fst ℝ Par K))).comp t) ((0,0),0) := by
    exact (ht0 ▸ hDh).comp _ t.hasFDerivAt
  have hDC : (((ell.comp (B.comp (ContinuousLinearMap.fst ℝ Par K))).comp t).comp
      (ContinuousLinearMap.inr ℝ (A × K) C)) = ContinuousLinearMap.id ℝ C := by
    apply ContinuousLinearMap.ext
    intro q
    change ell (B (e.symm (0,q))) = q
    rw [hei]
    change ell (B ((0:Par) + J q)) = q
    rw [zero_add]
    have hj := DFunLike.congr_fun hJ q
    exact hj
  obtain ⟨U₂,Vc,η,hU₂,hVc,h0U₂,h0Vc,hη0,hηmap,hη,hggraph,hgood⟩ :=
    OriginalASDRelativeSardBaire.original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_box
      A K c g Ω _ hΩ h0Ω hg hg0 hDg hDC
  obtain ⟨P,Wk,hP,h0P,hWk,h0Wk,hPW⟩ := mem_nhds_prod_iff'.mp (hU₂.mem_nhds h0U₂)
  obtain ⟨r,hr,hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hWk.mem_nhds h0Wk)
  let ballK : Set K := Metric.closedBall 0 r
  have hLK : IsCompact ballK := isCompact_closedBall _ _
  let good : Set (A × C) := {a ∈ P ×ˢ Vc | ∀ k ∈ ballK, g ((a.1,k),a.2) = 0 →
    Function.Surjective ((fderiv ℝ g ((a.1,k),a.2)).comp
      ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K)))}
  obtain ⟨hgoodOpen,hgoodDense⟩ := hgood P Wk Vc ballK hP hWk hVc hPW Subset.rfl hLK hrW
  let ex : (K × W) ≃L[ℝ] X := K.prodEquivOfIsTopCompl W K.isTopCompl_orthogonal
  let coords : Par × X → (A × C) × (K × W) := fun z => (e z.1,ex.symm z.2)
  have hcoords : Continuous coords := by fun_prop
  let V : Set Par := e ⁻¹' (P ×ˢ Vc)
  let Cap : Set (Par × X) := coords ⁻¹' ((P ×ˢ Vc) ×ˢ (ballK ×ˢ Vw))
  let U : Set (Par × X) := coords ⁻¹' ((P ×ˢ Vc) ×ˢ (Metric.ball 0 r ×ˢ Vw))
  let Bad : Set Par := V \ e ⁻¹' good
  have hCap (p : Par) (x : X) (hx : (p,x) ∈ Cap) :
      (p,(ex.symm x).1) ∈ U₁ := by
    have hh := (hggraph ((e p).1,(ex.symm x).1) (hPW ⟨hx.1.1,hrW hx.2.1⟩) (e p).2 hx.1.2).1
    change t (((e p).1,(ex.symm x).1),(e p).2) ∈ U₁ at hh
    rw [hte] at hh
    exact hh
  have hsplit (x : X) : ((ex.symm x).1:X) + ((ex.symm x).2:X) = x := ex.apply_symm_apply x
  have hCapO : Cap ⊆ O := by
    intro z hz
    have hh := (hgraph (z.1,(ex.symm z.2).1) (hCap _ _ hz) (ex.symm z.2).2 hz.2.2).1
    simpa only [hsplit] using hh
  have hder (p : Par) (x : X) (hx : (p,x) ∈ Cap) :
      (fderiv ℝ (fun k : K => h (p,k)) (ex.symm x).1) =
        (fderiv ℝ g (((e p).1,(ex.symm x).1),(e p).2)).comp
          ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K)) := by
    let z : (A × K) × C := (((e p).1,(ex.symm x).1),(e p).2)
    have hz : z ∈ Ω := (hggraph _ (hPW ⟨hx.1.1,hrW hx.2.1⟩) _ hx.1.2).1
    have hgd := (hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hdz : HasFDerivAt (fun k : K => (((e p).1,k),(e p).2))
        ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K))
        (ex.symm x).1 := by
      convert (((hasFDerivAt_const (𝕜 := ℝ) (e p).1 (ex.symm x).1).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (ex.symm x).1)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (e p).2 (ex.symm x).1)) using 1 <;> try rfl
    have hgd' : HasFDerivAt g (fderiv ℝ g z) (((e p).1,(ex.symm x).1),(e p).2) := hgd.hasFDerivAt
    have hd := hgd'.comp (ex.symm x).1 hdz
    have hfn : (fun k : K => g (((e p).1,k),(e p).2)) = fun k : K => h (p,k) := by
      funext k; change h (t (((e p).1,k),(e p).2)) = h (p,k); rw [hte]
    dsimp only [Function.comp_def] at hd
    rw [hfn] at hd
    exact hd.fderiv
  have hbadEq : Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x)} := by
    ext p
    constructor
    · rintro ⟨hp,hng⟩
      have hng' : ¬ ∀ k ∈ ballK, g (((e p).1,k),(e p).2) = 0 →
          Function.Surjective ((fderiv ℝ g (((e p).1,k),(e p).2)).comp
            ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K))) :=
        fun hall => hng ⟨hp,hall⟩
      push Not at hng'
      obtain ⟨k,hk,hgz,hn⟩ := hng'
      have hpk : (p,k) ∈ U₁ := by
        have hh := (hggraph ((e p).1,k) (hPW ⟨hp.1,hrW hk⟩) (e p).2 hp.2).1
        change t (((e p).1,k),(e p).2) ∈ U₁ at hh
        rw [hte] at hh
        exact hh
      have hhz : h (p,k) = 0 := by change h (t (((e p).1,k),(e p).2)) = 0 at hgz; rwa [hte] at hgz
      let x : X := (k:X) + (σ (p,k):X)
      have hex : ex.symm x = (k,σ (p,k)) := by
        change ex.symm (ex (k,σ (p,k))) = _
        exact ex.symm_apply_apply _
      have hx : (p,x) ∈ Cap := by
        change e p ∈ P ×ˢ Vc ∧ ex.symm x ∈ ballK ×ˢ Vw
        rw [hex]
        exact ⟨hp,hk,hσmap hpk⟩
      refine ⟨hp,x,hx,(hzero (p,k) hpk).mpr hhz,?_⟩
      intro hsurj
      have hs := (hreg (p,k) hpk).mp hsurj
      have hd := hder p x hx
      rw [hex] at hd
      rw [hd] at hs
      exact hn hs
    · rintro ⟨hp,x,hx,hFx,hn⟩
      refine ⟨hp,?_⟩
      intro hgp
      let k : K := (ex.symm x).1
      let w : W := (ex.symm x).2
      have hw : w = σ (p,k) := (hgraph (p,k) (hCap _ _ hx) w hx.2.2).2.mp (by
        change F (p,(k:X)+(w:X)) - S (ell (F (p,(k:X)+(w:X)))) = 0
        rw [show (k:X)+(w:X) = x from hsplit x,hFx,map_zero,map_zero,sub_self])
      have hxσ : x = (k:X) + (σ (p,k):X) := by rw [← hw]; exact (hsplit x).symm
      have hgz : g (((e p).1,k),(e p).2) = 0 := by
        have hz := (hzero (p,k) (hCap _ _ hx)).mp (hxσ ▸ hFx)
        change h (t (((e p).1,k),(e p).2)) = 0
        rw [hte]
        exact hz
      have hs := hgp.2 k hx.2.1 hgz
      rw [← hder p x hx] at hs
      have hs' := (hreg (p,k) (hCap _ _ hx)).mpr hs
      rw [← hxσ] at hs'
      exact hn hs'
  have hv : IsOpen V := (hP.prod hVc).preimage e.continuous
  have hpreGood : IsOpen (e ⁻¹' good) := hgoodOpen.preimage e.continuous
  refine ⟨U,Cap,V,Bad,?_,?_,?_,hCapO,hv,?_,hbadEq,fun _ hp => hp.1,?_,?_⟩
  · exact ((hP.prod hVc).prod (Metric.isOpen_ball.prod hVw)).preimage hcoords
  · change e 0 ∈ P ×ˢ Vc ∧ ex.symm 0 ∈ Metric.ball 0 r ×ˢ Vw
    simpa using And.intro (And.intro h0P h0Vc)
      (And.intro (Metric.mem_ball_self (x := (0:K)) hr) h0Vw)
  · intro z hz; exact ⟨hz.1,Metric.ball_subset_closedBall hz.2.1,hz.2.2⟩
  · rintro p ⟨z,hz,rfl⟩; exact hz.1
  · intro p hp
    exact ⟨hp.2,(closure_minimal (fun _ hx => hx.2) hpreGood.isClosed_compl) hp.1⟩
  · intro p hp
    apply mem_closure_iff.mpr
    intro T hT hpT
    obtain ⟨a,haT,hag⟩ := mem_closure_iff.mp (hgoodDense hp)
      (e.symm ⁻¹' T) (hT.preimage e.symm.continuous) (by simpa using hpT)
    refine ⟨e.symm a,haT,?_,?_⟩
    · change e (e.symm a) ∈ P ×ˢ Vc
      simpa using hag.1
    · intro hbad
      apply hbad.2
      change e (e.symm a) ∈ good
      rw [e.apply_symm_apply]
      exact hag

run_cmd Lean.logInfo "AGY27 CENTERED_CHART_END"

theorem original_physical_relative_sep_gives_an_exact_inner_chart_and_bad_projection :
    original_physical_relative_sep_gives_an_exact_inner_chart_and_bad_projectionExpected.{u,v,w,z,s} := by
  classical
  intro Par X Y X₁ Y₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F O z₀ hO hz₀ hF hFz Q₁ Q B iY core
    hQ₁ hQ hrange hdense hDF hsep regular
  obtain ⟨c,ell,S,R,J,heQ,heS,hQR,hR,hJ⟩ :=
    physical_directions Q₁ Q B iY core hQ₁ hQ hrange hdense hsep
  let F₀ : Par × X → Y := fun z => F (z₀ + z)
  let O₀ : Set (Par × X) := (fun z => z₀ + z) ⁻¹' O
  have hO₀ : IsOpen O₀ := hO.preimage (by fun_prop)
  have h0O₀ : (0,0) ∈ O₀ := by change z₀ + 0 ∈ O; simpa using hz₀
  have hF₀ : ContDiffOn ℝ ∞ F₀ O₀ :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hF₀0 : F₀ (0,0) = 0 := by change F (z₀ + 0) = 0; simpa using hFz
  have hDF₀ : HasFDerivAt F₀ (B.comp (ContinuousLinearMap.fst ℝ Par X) +
      Q.comp (ContinuousLinearMap.snd ℝ Par X)) (0,0) :=
    (hasFDerivAt_comp_add_left z₀).mpr (by change HasFDerivAt F _ (z₀ + 0); simpa using hDF)
  obtain ⟨U₀,Cap₀,V₀,Bad₀,hU₀,h0U₀,hUC₀,hCO₀,hV₀,hCV₀,hBad₀,hBV₀,hcl₀,hd₀⟩ :=
    centered_chart F₀ O₀ hO₀ h0O₀ hF₀ hF₀0 c Q B ell S R J hQ heQ heS hQR hR hJ hDF₀
  let tr : (Par × X) ≃ₜ (Par × X) := (Homeomorph.addLeft z₀).symm
  let tp : Par ≃ₜ Par := (Homeomorph.addLeft z₀.1).symm
  let U := tr ⁻¹' U₀
  let Cap := tr ⁻¹' Cap₀
  let V := tp ⁻¹' V₀
  let Bad := tp ⁻¹' Bad₀
  have htr (z : Par × X) : tr z = (z.1-z₀.1,z.2-z₀.2) := by
    change (-z₀.1+z.1,-z₀.2+z.2) = _
    congr 1 <;> abel
  have htp (p : Par) : tp p = p-z₀.1 := by
    change -z₀.1+p = p-z₀.1
    abel
  have hshift (p : Par) (x : X) : z₀+(p,x) = (z₀.1+p,z₀.2+x) := rfl
  have hval (p : Par) (x : X) : F₀ (tp p,x-z₀.2) = F (p,x) := by
    simp [F₀,htp,hshift]
  have hder (p : Par) (x : X) :
      fderiv ℝ (fun x' : X => F₀ (tp p,x')) (x-z₀.2) =
        fderiv ℝ (fun x' : X => F (p,x')) x := by
    have hf : (fun x' : X => F₀ (tp p,x')) = fun x' : X => F (p,z₀.2+x') := by
      funext x'; simp [F₀,htp,hshift]
    rw [hf]
    have hd := fderiv_comp_add_left (𝕜 := ℝ) (f := fun x' : X => F (p,x')) (x := x-z₀.2) z₀.2
    simpa using hd
  refine ⟨U,Cap,V,Bad,hU₀.preimage tr.continuous,?_,fun _ hz => hUC₀ hz,?_,
    hV₀.preimage tp.continuous,?_,?_,fun _ hp => hBV₀ hp,?_,?_⟩
  · change tr z₀ ∈ U₀
    rw [htr]
    simpa only [sub_self] using h0U₀
  · intro z hz
    have hh := hCO₀ hz
    change z₀ + tr z ∈ O at hh
    rw [htr,hshift] at hh
    simpa using hh
  · rintro p ⟨z,hz,rfl⟩
    exact hCV₀ ⟨tr z,hz,by simp [htr,htp]⟩
  · ext p
    change tp p ∈ Bad₀ ↔ _
    rw [hBad₀]
    constructor
    · rintro ⟨hp,x,hx,hFx,hn⟩
      refine ⟨hp,z₀.2+x,?_,?_,?_⟩
      · change tr (p,z₀.2+x) ∈ Cap₀
        simpa [htr,htp] using hx
      · simpa [F₀,htp,hshift] using hFx
      · have hd := hder p (z₀.2+x)
        simp only [add_sub_cancel_left] at hd
        change ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) (z₀.2+x))
        rw [← hd]
        exact hn
    · rintro ⟨hp,x,hx,hFx,hn⟩
      refine ⟨hp,x-z₀.2,?_,?_,?_⟩
      · simpa [Cap,htr,htp] using hx
      · rw [hval]; exact hFx
      · rw [hder]; exact hn
  · intro p hp
    have hc : tp p ∈ closure Bad₀ := by
      change p ∈ tp ⁻¹' closure Bad₀
      rw [tp.preimage_closure] 
      exact hp.1
    exact hcl₀ ⟨hc,hp.2⟩
  · intro p hp
    have hc := hd₀ hp
    have heq : V \ Bad = tp ⁻¹' (V₀ \ Bad₀) := rfl
    rw [heq,← tp.preimage_closure]
    exact hc

run_cmd Lean.logInfo "AGY27 COUNTABLE_BEGIN"

theorem original_inner_charts_supply_the_actual_countable_closed_parameter_cutoffs :
    original_inner_charts_supply_the_actual_countable_closed_parameter_cutoffsExpected.{u,v,w} := by
  classical
  intro Par X Y _ _ _ _ _ _ _ _ _ F O Oₚ hOₚ regular hlocal
  let Z := {z : Par × X // z ∈ O ∧ z.1 ∈ Oₚ ∧ F z = 0}
  have hcharts (z : Z) := hlocal z z.property.1 z.property.2.1 z.property.2.2
  choose U Cap V Bad hU hzU hUC hCO hV hCV hBad hBV hcl hd using hcharts
  have hinner (z : Z) : ∃ I ∈ nhds z.val.1, IsClosed I ∧ I ⊆ V z := by
    apply exists_mem_nhds_isClosed_subset
    exact (hV z).mem_nhds (hCV z ⟨z.val, hUC z (hzU z), rfl⟩)
  choose I hIz hI hIV using hinner
  let T : Option Z → Set (Par × X) := fun a =>
    a.elim ∅ (fun z => U z ∩ Prod.fst ⁻¹' interior (I z))
  have hT (a : Option Z) : IsOpen (T a) := by
    cases a with
    | none => exact isOpen_empty
    | some z => exact (hU z).inter (isOpen_interior.preimage continuous_fst)
  let zeros : Set (Par × X) := {z | z ∈ O ∧ z.1 ∈ Oₚ ∧ F z = 0}
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof zeros).indexed_countable_subcover T hT
    (by
      intro z hz
      exact mem_iUnion.mpr ⟨some ⟨z,hz⟩, hzU ⟨z,hz⟩,
        mem_interior_iff_mem_nhds.mpr (hIz ⟨z,hz⟩)⟩)
  let V' : ℕ → Set Par := fun j => (f j).elim ∅ V
  let I' : ℕ → Set Par := fun j => (f j).elim ∅ I
  let B' : ℕ → Set Par := fun j => (f j).elim ∅ Bad
  refine ⟨V',I',B',?_,?_⟩
  · intro j
    dsimp [V',I',B']
    cases f j with
    | none => simp
    | some z => exact ⟨hV z,hI z,hIV z,hBV z,hcl z,hd z⟩
  · intro p hp
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      change p ∈ (f j).elim ∅ I ∩ (f j).elim ∅ Bad at hj
      cases he : f j with
      | none => simp [he] at hj
      | some z =>
        simp only [he,Option.elim_some] at hj
        rw [hBad z] at hj
        obtain ⟨x,hx,hFx,hn⟩ := hj.2.2
        exact ⟨x,hCO z hx,hFx,hn⟩
    · rintro ⟨x,hx,hFx,hn⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hf ⟨hx,hp,hFx⟩)
      change (p,x) ∈ (f j).elim ∅ (fun z => U z ∩ Prod.fst ⁻¹' interior (I z)) at hj
      cases he : f j with
      | none => simp [he] at hj
      | some z =>
        simp only [he,Option.elim_some] at hj
        apply mem_iUnion.mpr
        refine ⟨j,?_⟩
        change p ∈ (f j).elim ∅ I ∩ (f j).elim ∅ Bad
        simp only [he,Option.elim_some]
        refine ⟨interior_subset hj.2,?_⟩
        rw [hBad z]
        exact ⟨hIV z (interior_subset hj.2),x,hUC z hj.1,hFx,hn⟩

run_cmd Lean.logInfo "AGY27 COUNTABLE_END"

run_cmd Lean.logInfo "AGY27 GLOBAL_BEGIN"

theorem original_fixed_end_relative_sep_gives_the_exact_global_residual_regular_set :
    original_fixed_end_relative_sep_gives_the_exact_global_residual_regular_setExpected.{u,v,w,z,s} := by
  classical
  intro Par X Y X₁ Y₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F O Oₚ hO hOₚ h0 hF hpoint regular
  have hcharts (z₀ : Par × X) (hz₀ : z₀ ∈ O) (hp₀ : z₀.1 ∈ Oₚ) (hFz : F z₀ = 0) :
      ∃ (U Cap : Set (Par × X)) (V Bad : Set Par),
        IsOpen U ∧ z₀ ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
        IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
        Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧ ¬ regular p x} ∧
        Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad) := by
    obtain ⟨Q₁,Q,B,iY,core,hQ₁,hQ,hrange,hdense,hDF,hsep⟩ := hpoint z₀ hz₀ hp₀ hFz
    exact original_physical_relative_sep_gives_an_exact_inner_chart_and_bad_projection
      Par X Y X₁ Y₀ F O z₀ hO hz₀ hF hFz Q₁ Q B iY core hQ₁ hQ hrange hdense hDF hsep
  obtain ⟨V,I,Bad,hlocal,hexact⟩ :=
    original_inner_charts_supply_the_actual_countable_closed_parameter_cutoffs
      Par X Y F O Oₚ hOₚ hcharts
  obtain ⟨G,hG,hGδ,hdG,hregular,hseq⟩ :=
    OriginalASDRelativeSardBaire.original_countable_relative_cutoffs_select_a_regular_small_perturbation_sequence
      Par X Y F O Oₚ hOₚ h0 V I Bad hlocal (by
        intro p hp x hx hFx hn
        exact mem_iUnion.mp ((hexact p hp).mpr ⟨x,hx,hFx,hn⟩))
  refine ⟨G,?_,hGδ,hdG,hseq⟩
  ext p
  constructor
  · intro hp
    have hpO : p ∈ Oₚ := by rw [hG] at hp; exact hp.1
    exact ⟨hpO,hregular p hp⟩
  · rintro ⟨hp,hpall⟩
    rw [hG]
    refine ⟨hp,?_⟩
    intro hbad
    obtain ⟨x,hx,hFx,hn⟩ := (hexact p hp).mp hbad
    exact hn (hpall x hx hFx)

run_cmd Lean.logInfo "AGY27 GLOBAL_END_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeGlobalRegularity
