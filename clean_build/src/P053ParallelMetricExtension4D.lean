import Lean.Elab.Command
import P053ParallelMetricField
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


/-! Four-dimensional codimension-two extension calculus. A specified linear
coordinate split separates the two tangential coordinates from the original
complex normal plane. Every local extension is F z b for the same supplied
smooth parallel frame F; its value agrees with the original off-axis field.
The actual native connection, metric compatibility, frame, and PDE are
supplied by the original geometric application, not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function Filter Metric
open scoped Topology ContDiff InnerProductSpace
namespace P053.ParallelMetricExtension4D
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "T" => EuclideanSpace ℝ (Fin 2)
variable (split : E ≃L[ℝ] (T × ℂ))
universe u v w
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev punctured (U : Set E) := U ∩ {z | (split z).2 ≠ 0}

theorem continuous_eq_of_offAxis {U : Set E} (hU : IsOpen U)
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] {f g : E → Z} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, (split x).2 ≠ 0 → f x = g x) {x : E} (hx : x ∈ U) : f x = g x := by
  by_cases hz : (split x).2 = 0
  · let ξ : ℂ → E := fun z => split.symm ((split x).1,z)
    have hξ : Continuous ξ := split.symm.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hξ0 : ξ 0 = x := by
      apply split.injective
      change split (split.symm ((split x).1,0)) = split x
      rw [split.apply_symm_apply]
      exact Prod.ext rfl hz.symm
    have hf' : ContinuousAt (f ∘ ξ) 0 := by
      have hc : ContinuousAt f (ξ 0) := by rw [hξ0]; exact hf.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hg' : ContinuousAt (g ∘ ξ) 0 := by
      have hc : ContinuousAt g (ξ 0) := by rw [hξ0]; exact hg.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hlim : f (ξ 0) = g (ξ 0) := by
      apply tendsto_nhds_unique_of_eventuallyEq
        (hf'.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds))
        (hg'.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds))
      have hD : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ξ z ∈ U := by
        apply nhdsWithin_le_nhds
        apply hξ.continuousAt
        rw [hξ0]
        exact hU.mem_nhds hx
      have hn : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
      filter_upwards [hD,hn] with z hzD hzne
      apply he (ξ z) hzD
      change (split (ξ z)).2 ≠ 0
      simpa only [ξ,split.apply_symm_apply] using hzne
    simpa only [hξ0] using hlim
  · exact he x hx hz


theorem punctured_ball_connected {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : ℂ) r \ {0}) := by
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hs : e.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = ball (0 : ℂ) r := OpenPartialHomeomorph.univBall_target _ hr
  have he0 : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hi : e '' ({0}ᶜ : Set ℂ) = ball (0 : ℂ) r \ {0} := by
    apply Set.Subset.antisymm
    · rintro y ⟨z,hz,rfl⟩
      refine ⟨ht ▸ e.map_source (hs.symm ▸ Set.mem_univ z),?_⟩
      intro he
      have hz0 : z = 0 := e.injOn (hs.symm ▸ Set.mem_univ z) (hs.symm ▸ Set.mem_univ 0)
        (he.trans he0.symm)
      exact hz hz0
    · intro y hy
      have hyT : y ∈ e.target := ht.symm ▸ hy.1
      refine ⟨e.symm y,?_,e.right_inv hyT⟩
      intro hz
      have h0 : y = 0 := by
        rw [← e.right_inv hyT,hz,he0]
      exact hy.2 h0
  rw [← hi]
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).image
    (OpenPartialHomeomorph.continuous_univBall _ _)

def box (x : E) (r : ℝ) : Set E :=
  split ⁻¹' (ball (split x).1 r ×ˢ ball (0 : ℂ) r)

theorem box_open (x : E) (r : ℝ) : IsOpen (box split x r) :=
  (isOpen_ball.prod isOpen_ball).preimage split.continuous

theorem mem_box (x : E) {r : ℝ} (hr : 0 < r) (hx : (split x).2 = 0) :
    x ∈ box split x r := by
  simp only [box,Set.mem_preimage,Set.mem_prod,mem_ball,dist_self,hx]
  exact ⟨hr,hr⟩

theorem punctured_box_image (x : E) (r : ℝ) :
    box split x r ∩ {y | (split y).2 ≠ 0} =
      split.symm '' (ball (split x).1 r ×ˢ (ball (0 : ℂ) r \ {0})) := by
  ext y
  constructor
  · intro hy
    refine ⟨split y,⟨hy.1.1,hy.1.2,hy.2⟩,split.symm_apply_apply y⟩
  · rintro ⟨z,hz,rfl⟩
    simpa only [box,Set.mem_preimage,split.apply_symm_apply,Set.mem_setOf_eq,
      Set.mem_inter_iff,Set.mem_prod,Set.mem_diff,Set.mem_singleton_iff] using
      (show (z.1 ∈ ball (split x).1 r ∧ z.2 ∈ ball (0 : ℂ) r) ∧ z.2 ≠ 0 from
        ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩)

theorem punctured_box_connected (x : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (box split x r ∩ {y | (split y).2 ≠ 0}) := by
  rw [punctured_box_image split]
  exact ((isPathConnected_ball hr).prod (punctured_ball_connected hr)).image split.symm.continuous

theorem exists_box_inside {U : Set E} (hU : IsOpen U) (x : E)
    (hx : x ∈ U) (ha : (split x).2 = 0) :
    ∃ r : ℝ, 0 < r ∧ box split x r ⊆ U := by
  have hopen : IsOpen (split.symm ⁻¹' U) := hU.preimage split.symm.continuous
  have hm : split x ∈ split.symm ⁻¹' U := by
    simpa only [Set.mem_preimage,split.symm_apply_apply] using hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen _ hm
  refine ⟨r,hr,?_⟩
  intro y hy
  have hm' : split y ∈ ball (split x) r := by
    have hc : ((split x).1,(0 : ℂ)) = split x := Prod.ext rfl ha.symm
    rw [← hc,← ball_prod_same]
    exact hy
  simpa only [Set.mem_preimage,split.symm_apply_apply] using hsub hm'


structure LocalExtension (U : Set E) (f : E → V) (x : E) where
  domain : Set E
  isOpen_domain : IsOpen domain
  point_mem : x ∈ domain
  subset : domain ⊆ U
  field : E → V
  smooth : ContDiffOn ℝ ∞ field domain
  readback : ∀ y ∈ domain, (split y).2 ≠ 0 → field y = f y

variable (U : Set E) (f : E → V)
  (hlocal : ∀ x ∈ U, Nonempty (LocalExtension split U f x))

def localChoice (x : E) (hx : x ∈ U) : LocalExtension split U f x :=
  Classical.choice (hlocal x hx)

def extension (x : E) : V := by
  classical
  exact if hx : x ∈ U then (localChoice split U f hlocal x hx).field x else 0

theorem extension_germ (x : E) (hx : x ∈ U) (G : LocalExtension split U f x)
    (y : E) (hy : y ∈ G.domain) : extension split U f hlocal y = G.field y := by
  have hyU := G.subset hy
  rw [extension, dif_pos hyU]
  let H := localChoice split U f hlocal y hyU
  change H.field y = G.field y
  exact continuous_eq_of_offAxis split
    (H.isOpen_domain.inter G.isOpen_domain)
    (H.smooth.continuousOn.mono inter_subset_left)
    (G.smooth.continuousOn.mono inter_subset_right)
    (fun z hz hne => (H.readback z hz.1 hne).trans (G.readback z hz.2 hne).symm)
    ⟨H.point_mem,hy⟩

theorem extension_smooth : ContDiffOn ℝ ∞ (extension split U f hlocal) U := by
  intro x hx
  let G := localChoice split U f hlocal x hx
  have hs : ContDiffOn ℝ ∞ (extension split U f hlocal) G.domain :=
    G.smooth.congr (fun y hy => extension_germ split U f hlocal x hx G y hy)
  exact (hs.contDiffAt (G.isOpen_domain.mem_nhds G.point_mem)).contDiffWithinAt

theorem extension_readback (x : E) (hx : x ∈ U) (hne : (split x).2 ≠ 0) :
    extension split U f hlocal x = f x := by
  rw [extension,dif_pos hx]
  exact (localChoice split U f hlocal x hx).readback x
    (localChoice split U f hlocal x hx).point_mem hne

theorem extension_unique (hU : IsOpen U) (g : E → V) (hg : ContDiffOn ℝ ∞ g U)
    (hread : ∀ x ∈ U, (split x).2 ≠ 0 → g x = f x) :
    EqOn (extension split U f hlocal) g U := by
  intro x hx
  exact continuous_eq_of_offAxis split hU
    (extension_smooth split U f hlocal).continuousOn hg.continuousOn
    (fun y hy hne => (extension_readback split U f hlocal y hy hne).trans (hread y hy hne).symm) hx


section Parallel
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem localParallelExtension (B U : Set E) (hU : IsOpen U) (hUB : U ⊆ B)
    (hconn : IsPreconnected (punctured split U)) (hne : (punctured split U).Nonempty)
    (x : E) (hx : x ∈ U)
    (Γ : E → E →L[ℝ] V →L[ℝ] V)
    (hΓ : ∀ z ∈ U, ∀ v a b, inner ℝ (Γ z v a) b + inner ℝ a (Γ z v b) = 0)
    (F : E → W →L[ℝ] V) (hF : ContDiffOn ℝ ∞ F U)
    (J : ∀ z ∈ U, W ≃ₗᵢ[ℝ] V)
    (hJ : ∀ z (hz : z ∈ U) a, J z hz a = F z a)
    (hPF : ∀ a z, z ∈ U → ∀ v,
      fderiv ℝ (fun y => F y a) z v + Γ z v (F z a) = 0)
    (G : E → V) (hG : ContDiffOn ℝ ∞ G (punctured split U))
    (hPG : ∀ z ∈ punctured split U, ∀ v, fderiv ℝ G z v + Γ z v (G z) = 0) :
    ∃ H : LocalExtension split B G x,
      ∀ z ∈ H.domain, ∀ v,
        fderiv ℝ H.field z v + Γ z v (H.field z) = 0 := by
  obtain ⟨y,hy⟩ := hne
  let b := (J y hy.1).symm (G y)
  have hop : IsOpen (punctured split U) :=
    hU.inter (isOpen_ne.preimage split.continuous.snd)
  refine ⟨{
    domain := U
    isOpen_domain := hU
    point_mem := hx
    subset := hUB
    field := fun z => F z b
    smooth := hF.clm_apply contDiffOn_const
    readback := ?_ },?_⟩
  · intro z hz haxis
    have hzu : z ∈ punctured split U := ⟨hz,haxis⟩
    have he := ParallelMetricField.frame_coordinates_constant
      (punctured split U) hop hconn Γ (fun z hz => hΓ z hz.1)
      F (fun z hz => J z hz.1) (fun z hz => hJ z hz.1)
      (fun a z hz => ((hF.clm_apply (contDiffOn_const (c := a))).contDiffAt
        (hU.mem_nhds hz.1)).differentiableAt (by simp))
      (fun a z hz => hPF a z hz.1)
      G (fun z hz => (hG.contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp))
      hPG z y hzu hy
    change (J z hz).symm (G z) = b at he
    rw [← hJ z hz b,← he,LinearIsometryEquiv.apply_symm_apply]
  · exact hPF b

theorem glued_parallel (B : Set E) (G : E → V)
    (hlocal : ∀ x ∈ B, Nonempty (LocalExtension split B G x))
    (Γ : E → E →L[ℝ] V →L[ℝ] V)
    (hparallel : ∀ x ∈ B, ∃ H : LocalExtension split B G x,
      ∀ z ∈ H.domain, ∀ v,
        fderiv ℝ H.field z v + Γ z v (H.field z) = 0)
    (x : E) (hx : x ∈ B) (v : E) :
    fderiv ℝ (extension split B G hlocal) x v +
      Γ x v (extension split B G hlocal x) = 0 := by
  obtain ⟨H,hH⟩ := hparallel x hx
  have he : extension split B G hlocal =ᶠ[𝓝 x] H.field := by
    filter_upwards [H.isOpen_domain.mem_nhds H.point_mem] with y hy
    exact extension_germ split B G hlocal x hx H y hy
  rw [he.fderiv_eq,he.self_of_nhds]
  exact hH x H.point_mem v

end Parallel
#print axioms continuous_eq_of_offAxis
#print axioms punctured_ball_connected
#print axioms punctured_box_connected
#print axioms exists_box_inside
#print axioms extension_germ
#print axioms extension_smooth
#print axioms extension_readback
#print axioms extension_unique
#print axioms localParallelExtension
#print axioms glued_parallel
end P053.ParallelMetricExtension4D
