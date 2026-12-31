import KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
import KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheOriginPatchExtendsTheActualSpanCorrection
import KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallCutoffGivesThePatchedSpaceItsActualOpenHalfRay
import KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000


open Set Function Filter WithLp
open scoped Topology ContDiff BigOperators InnerProductSpace
open scoped NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalTheOriginPatchExtendsTheActualSpanCorrection OriginalAnArbitrarilySmallCutoffGivesThePatchedSpaceItsActualOpenHalfRay

open KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
open private mixed_tests brackets_have_zero_scalar saturated_has_zero_scalar projected_equivariance from
  KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
open private ambient_onto_near_zero from KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints

namespace KnotHolonomy.ProofExecution20261113.OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc

universe u

private theorem ambient_onto_along_selected_cut.{v, w}
    {X : Type u} {Y : Type v} {V : Type w}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (q : Y →L[ℝ] V) (π : Y →L[ℝ] q.ker) (hπ : ∀ y : q.ker, π y.val = y)
    (Λ : V →L[ℝ] ℝ) (hrange : Tcorr.range = (Λ.comp q).ker)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y)
    (hcorr : ∀ x, Tcorr x = T x + L (toLp 2 (x,(0:ℝ))))
    (hcol : ∀ x, q (Tcorr x) = q (T x))
    (t : ℝ) (ht : 0 < t) (G : X → Y) (χ : X → ℝ)
    (hone : ∀ᶠ x in 𝓝 (0:X), χ x = 1)
    (hown : ∀ x ∈ {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0},
      G x = χ x • L (toLp 2 (x,(0:ℝ)))) :
    let F := fun x => T x + (1/2:ℝ) • B x x + G x
    ContDiffAt ℝ 1 F 0 →
    ∀ᶠ x in 𝓝 0, Function.Surjective (π.comp (fderiv ℝ F x)) := by
  intro F hF
  apply ambient_onto_near_zero F hF q π hπ Λ Tcorr hrange B (1/2:ℝ)
  filter_upwards [Metric.closedBall_mem_nhds (0:X) ht,hone] with z hz hχ
  intro h
  dsimp only [F]
  rw [hown z ⟨hz,(hcol z).symm.trans h⟩,hχ,one_smul,hcorr,add_right_comm]

/-- Request the small radius only after extending the slice and choosing its
    smooth window. The output includes both the raw projected equation and the
    local models consumed at every ordinary point. -/
theorem cut_last_on_the_selected_rows :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    ∀ f : Y, 0 < Λ f →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    (∀ x, ι (T (R x)) = U (ι (T x))) →
    let V₁ := WithLp 2 (X × ℝ);
    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    ∀ (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∀ (V₀ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (q : Y →L[ℝ] V₀),
    (∀ x z, q (B x z) = 0) → (∀ v, q (L v) = 0) →

    ∀ pairs : List (Y × Y),
      (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
      (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
    ∀ (σ : V₀ →L[ℝ] Y) (π : Y →L[ℝ] q.ker),
      (∀ z, (π z).val = z - σ (q z)) →
    let f₀ := fun x => (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x
    ∀ (Q₀ : Type u) [TopologicalSpace Q₀] [T2Space Q₀]
      (proj : X → Q₀) (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y),
      Function.Surjective proj → IsOpenMap proj → Continuous proj →
      (∀ x y, proj x = proj y → ∃ F, Ad F ∧ F x = y) →
      (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
      Ad id → (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
      (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
      (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
      (∀ F, Ad F → ContDiff ℝ ∞ F) → (∀ w : ℂ, ‖w‖ = 1 → Ad (ρ w)) →
      A id = LinearMap.id →
      (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
      (∀ F, Ad F → Function.Injective (A F)) →
      (∀ F, Ad F → ∀ x, A F (f₀ x) = f₀ (F x)) →
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, A F (B p z) = B (U p) (U z)) →
    ∀ (Old : Set Q₀) (free : X → Prop), IsCompact Old →
      (∀ x, f₀ x = 0 ↔ proj x ∈ Old) →
      (∀ x, f₀ x = 0 → proj x ≠ proj 0 → free x) →
    ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (a : W → X → X),
      (∀ ξ, Ad (a ξ)) → (∀ ξ z, a (-ξ) (a ξ z) = z) →
      ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) →
    ∀ (c : X → W) (O₀ : Set X), IsOpen O₀ → 0 ∈ O₀ → ContDiffOn ℝ ∞ c O₀ →
    let ret := fun z => a (c z) z
    ret 0 = 0 → ContDiffOn ℝ ∞ ret O₀ →
    (∀ z ∈ O₀, q (T (ret z)) = 0 ∧ (q (T z) = 0 → ret z = z)) →
    ∀ t : ℝ, 0 < t →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0}
    (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    (∀ x ∈ D, ¬ free x → P x = 0) →
    let i := fun x : X => WithLp.toLp 2 (x, (0:ℝ))
    ∃ (χ : X → ℝ) (G : X → Y) (U₀ M : Set Q₀),
      ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
      (∀ F, Ad F → ∀ x, G (F x) = A F (G x)) ∧
      (∀ x, q (G x) = 0) ∧ (∀ x ∈ D, G x = χ x • L (i x)) ∧
      IsOpen U₀ ∧ M ⊆ U₀ ∧ IsCompact M ∧ proj 0 ∈ M ∧
      let Ω := proj ⁻¹' U₀
      let Ecut := fun x => χ x • L (i x)
      IsOpen Ω ∧
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V₁ t (Ecut (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x)) ∧
      let F := fun x => T x + (1/2:ℝ) • B x x + G x
      (∀ x, q (F x) = q (T x)) ∧
      (∀ x, π (F x) = 0 ↔ proj x ∈ M) ∧
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ π (F x) = 0 ∧ free x) ∧
      ∃ (s : NNReal → X) (d : NNReal), 0 < d ∧ s 0 = 0 ∧ ContinuousAt s 0 ∧
        (∀ᶠ t in 𝓝 (0 : NNReal), s t ∈ D ∧ π (F (s t)) = 0 ∧
          (0 < t → free (s t))) ∧
        Set.MapsTo (proj ∘ s) (Set.Iic d) M ∧ Set.InjOn (proj ∘ s) (Set.Iic d) ∧
        IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d} ∧
        ∃ e : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d},
          ∀ t, (e t).val.val = proj (s t.val) := by
  intro X Y Z _ _ _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hb P J
    ρ hrho hmul hform hdim hstable y hy T L hcompact hcorr hT V₁ Q K
    P' J' hp hj hl0 hlp hlj V₀ _ _ q hqB hqL pairs hpairs hspan σ π hπ f₀
    Q₀ _ _ proj Ad A hsurj ho hc hmove hproj hid hcomp hinv haff has hturn
    hA0 hAcomp hAi hf hB Old free hOld hold hfro W _ _ a ha hrev hac c O₀ hO₀ hz₀ hcs
    ret hret0 hrets hfixret t ht D hsmall haxis i
  have htwo (x z : X) (he : proj x = proj z) :
      ∃ F H : X → X, Ad H ∧ F x = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H := by
    obtain ⟨F,hF,hz⟩ := hmove _ _ he
    obtain ⟨H,hH,hHF,_⟩ := hinv _ hF
    exact ⟨F,H,hH,hz,hHF,has _ hF,has _ hH⟩
  obtain ⟨hJ0,hmixed⟩ := mixed_tests R B ι U hfix hb
  obtain ⟨_,hchoose⟩ := the_origin_patch_extends_the_actual_span_correction
    P J ρ B ι Q K hi hJ0 hform hmixed pairs hpairs L P' J' hspan hp hj hlp hlj
    proj Ad A hc ho hproj hid hcomp hinv haff htwo hA0 hAcomp hB
    a (q.comp T) ha hrev hac c O₀ hO₀ hz₀ hcs hret0 hrets
    (fun z hz => (hfixret z hz).1) t ht hsmall
  obtain ⟨O,W₀,r₀,hO,_,hOsub,hrD,_,_,hr₀,hrt,hball,hU,hUopen,hext⟩ := hchoose Old hOld
  let U₀ := (closure W₀)ᶜ ∪ proj '' O
  let F₁ := fun x => Tcorr x + (1/2:ℝ) • B x x
  obtain ⟨_,_,_,_,_,_,_,_κ,_,_,_V,ε,ξ,_,_,hε,hξ,hξ0,hξsol,_,_,hcut⟩ :=
    an_arbitrarily_small_cutoff_gives_the_patched_space_its_actual_open_half_ray
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hb
      ρ hrho hmul hform hdim hstable y hy T L hcompact hcorr hT
      P' J' hp hj hl0 hlp hlj V₀ q hqB hqL (1/2:ℝ)
  obtain ⟨r,hr,hrr,_,χ,hχ,_,hone,hχoff,hχρ,_hrow,hzero,_,_,_,_,hax,hray⟩ :=
    hcut r₀ hr₀
  have hoff (x : X) (hx : r ≤ ‖x‖) : χ x = 0 := hχoff x (by linarith)
  obtain ⟨G,hdesc,hmiss,hG,hown,_,_,hΩ,hpatch⟩ :=
    hext χ hχρ (fun x _ h => hoff x (hrr.le.trans h))
  have hqact := brackets_have_zero_scalar q B Ad A haff hB hqB P J pairs hpairs L hspan
  let g := fun x => χ x • L (i x)
  have hqG : ∀ x, q (G x) = 0 := saturated_has_zero_scalar q Ad A D g G
    (fun H hH x _ => (hqact H hH).2 (χ x) (i x)) hdesc hmiss
  let localF := fun x => T x + (1/2:ℝ) • B x x + g x
  have hsub (x : X) (hx : x ∈ Metric.closedBall (0:X) r) (hs : q (T x) = 0) :
      x ∈ D := ⟨Metric.closedBall_subset_closedBall (hrr.le.trans hrt) hx,hs⟩
  have hret (x : X) (hx : x ∈ O) :
      q (T (ret x)) = 0 ∧ proj (ret x) = proj x ∧ (q (T x) = 0 → ret x = x) :=
    ⟨(hfixret x (hOsub hx)).1,(hrD x hx).2,(hfixret x (hOsub hx)).2⟩
  have hgo (x : X) (_ : x ∈ D) (h : r ≤ ‖x‖) : g x = 0 := by
    dsimp only [g]
    rw [hoff x h,zero_smul]
  have hgaxis (x : X) (hx : x ∈ D) (hn : ¬free x) : g x = 0 := by
    have hh : T x + (1/2:ℝ) • B x x + g x = T x + (1/2:ℝ) • B x x :=
      hax x (haxis x hx hn)
    exact add_left_cancel (hh.trans (add_zero _).symm)
  have hdiag (x : X) (hx : q (T x) = 0) : f₀ x + g x = localF x := by
    change T x - σ (q (T x)) + (1/2:ℝ) • B x x + g x = _
    simp only [localF,hx,map_zero,sub_zero]
  obtain ⟨W₁,hW,hWz,_,hMsub,hlabels,hloc,hfree⟩ :=
    zero_labels_and_free_representatives proj Ad A hsurj ho hmove hproj f₀ Old hold hf
      free hfro (fun x => q (T x) = 0) (show q (T 0) = 0 by rw [map_zero,map_zero]) O hO ret
      (hrets.continuousOn.mono hOsub) hret U₀ hU (fun _ hx => Or.inr hx) r hr
      (fun _ hx => (hball (Metric.closedBall_subset_closedBall hrr.le hx)).1)
      D hsub (fun _ hx => hx.2) g G hdesc hmiss hG hown hgo hgaxis localF hzero hdiag
  let K₀ := {x | x ∈ Metric.closedBall (0:X) r ∧ localF x = 0}
  let M := (Old \ W₁) ∪ proj '' K₀
  have horbit (x : X) (hx : x ∈ Metric.closedBall (0:X) r) (hs : q (T x) = 0)
      (z : X) (hz : z ∈ Metric.closedBall (0:X) r) (hs' : q (T z) = 0)
      (he : proj x = proj z) : ∃ w : ℂ, ‖w‖ = 1 ∧ ρ w x = z := by
    obtain ⟨F,hF,rfl⟩ := hmove _ _ he
    obtain ⟨w,hw,hF'⟩ := hsmall F hF x (hsub x hx hs) (hsub _ hz hs')
    exact ⟨w,hw,(congrFun hF' x).symm⟩
  obtain ⟨hMc,hMz,d,hd,hm,hinj,hop,he⟩ :=
    hray Q₀ proj Old W₁ hc hOld hW hWz (fun w hw => hproj _ (hturn w hw)) horbit
  let F := fun x => T x + (1/2:ℝ) • B x x + G x
  obtain ⟨hcol,hraw,_,_⟩ := projected_equivariance q σ π hπ T B G hqB hqG Ad A hAi hG hf
  have hz (x : X) : π (F x) = 0 ↔ proj x ∈ M := by
    rw [← hlabels,← hraw]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  let s := fun t : NNReal => ξ ((t : ℝ) : ℂ)
  have hs0 : s 0 = 0 := by simpa only [s,NNReal.coe_zero,Complex.ofReal_zero] using hξ0
  have ht₀ : (0:ℂ) ∈ {k : ℂ | ‖k‖₊ < ε} := by simpa using hε
  have hoD : IsOpen {k : ℂ | ‖k‖₊ < ε} := isOpen_lt continuous_nnnorm continuous_const
  have hs : ContinuousAt s 0 := by
    have hco : Continuous (fun t : NNReal => ((t:ℝ) : ℂ)) := by fun_prop
    have hξc : ContinuousAt ξ (((0:NNReal):ℝ) : ℂ) := by
      simpa using hξ.continuousAt (hoD.mem_nhds ht₀)
    exact hξc.tendsto.comp (hco.tendsto (0 : NNReal))
  refine ⟨χ,G,U₀,M,hχ,hone,hG,hqG,hown,hUopen,hMsub,hMc,hMz,hΩ,hpatch,hcol,hz,
    ?_,s,d,hd,hs0,hs,?_,hm,hinj,hop,he⟩
  · intro m hmem hn
    obtain ⟨x,hx,_,hfr⟩ := hfree m hmem hn
    exact ⟨x,hx,(hz x).mpr (by rw [hx]; exact hmem),hfr⟩
  · have hs' : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
    have hc₀ : Tendsto (fun t : NNReal => ((t:ℝ) : ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      have hco : Continuous (fun t : NNReal => ((t:ℝ) : ℂ)) := by fun_prop
      simpa using hco.tendsto 0
    filter_upwards [hs' (Metric.closedBall_mem_nhds (0:X) hr),hs'.eventually hone,
      hc₀ (hoD.mem_nhds ht₀),Iio_mem_nhds hd] with t hb hone' hd' htd
    have hξ' : F₁ (s t) = 0 := (hξsol ((t:ℝ) : ℂ) hd').2.1
    have hl : localF (s t) = 0 := by
      dsimp only [localF,g,i]
      rw [hone',one_smul,add_right_comm,← hcorr]
      exact hξ'
    have hn (ht' : 0 < t) : proj (s t) ≠ proj 0 := by
      intro heq
      apply ht'.ne'
      apply hinj (Set.mem_Iic.mpr (Set.mem_Iio.mp htd).le) (Set.mem_Iic.mpr hd.le)
      change proj (s t) = proj (s 0)
      rw [hs0,heq]
    exact ⟨hsub _ hb (hzero _ hl),(hz _).mpr (Or.inr ⟨s t,⟨hb,hl⟩,rfl⟩),
      fun ht' => (hloc _ ⟨hb,hl⟩).2 (hn ht')⟩

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    ∀ f : Y, 0 < Λ f →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    (∀ x, ι (T (R x)) = U (ι (T x))) →
    let V₁ := WithLp 2 (X × ℝ);
    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    ∀ (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∀ (V₀ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (q : Y →L[ℝ] V₀),
    (∀ x z, q (B x z) = 0) → (∀ v, q (L v) = 0) →

    ∀ pairs : List (Y × Y),
      (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
      (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
    ∀ (σ : V₀ →L[ℝ] Y) (π : Y →L[ℝ] q.ker),
      (∀ z, (π z).val = z - σ (q z)) →
    let f₀ := fun x => (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x
    ∀ (Q₀ : Type u) [TopologicalSpace Q₀] [T2Space Q₀]
      (proj : X → Q₀) (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y),
      Function.Surjective proj → IsOpenMap proj → Continuous proj →
      (∀ x y, proj x = proj y → ∃ F, Ad F ∧ F x = y) →
      (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
      Ad id → (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
      (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
      (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
      (∀ F, Ad F → ContDiff ℝ ∞ F) → (∀ w : ℂ, ‖w‖ = 1 → Ad (ρ w)) →
      A id = LinearMap.id →
      (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
      (∀ F, Ad F → Function.Injective (A F)) →
      (∀ F, Ad F → ∀ x, A F (f₀ x) = f₀ (F x)) →
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, A F (B p z) = B (U p) (U z)) →
    ∀ (Old : Set Q₀) (free : X → Prop), IsCompact Old →
      (∀ x, f₀ x = 0 ↔ proj x ∈ Old) →
      (∀ x, f₀ x = 0 → proj x ≠ proj 0 → free x) →
    ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (a : W → X → X),
      (∀ ξ, Ad (a ξ)) → (∀ ξ z, a (-ξ) (a ξ z) = z) →
      ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) →
    ∀ (c : X → W) (O₀ : Set X), IsOpen O₀ → 0 ∈ O₀ → ContDiffOn ℝ ∞ c O₀ →
    let ret := fun z => a (c z) z
    ret 0 = 0 → ContDiffOn ℝ ∞ ret O₀ →
    (∀ z ∈ O₀, q (T (ret z)) = 0 ∧ (q (T z) = 0 → ret z = z)) →
    ∀ t : ℝ, 0 < t →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0}
    (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    (∀ x ∈ D, ¬ free x → P x = 0) →
    let i := fun x : X => WithLp.toLp 2 (x, (0:ℝ))
    ∃ (χ : X → ℝ) (G : X → Y) (U₀ M : Set Q₀),
      ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
      (∀ F, Ad F → ∀ x, G (F x) = A F (G x)) ∧
      (∀ x, q (G x) = 0) ∧ (∀ x ∈ D, G x = χ x • L (i x)) ∧
      IsOpen U₀ ∧ M ⊆ U₀ ∧ IsCompact M ∧ proj 0 ∈ M ∧
      let Ω := proj ⁻¹' U₀
      let Ecut := fun x => χ x • L (i x)
      IsOpen Ω ∧
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V₁ t (Ecut (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x)) ∧
      let F := fun x => T x + (1/2:ℝ) • B x x + G x
      (∀ x, q (F x) = q (T x)) ∧
      (∀ x, π (F x) = 0 ↔ proj x ∈ M) ∧
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ π (F x) = 0 ∧ free x) ∧
      ∃ (s : NNReal → X) (d : NNReal), 0 < d ∧ s 0 = 0 ∧ ContinuousAt s 0 ∧
        (∀ᶠ t in 𝓝 (0 : NNReal), s t ∈ D ∧ π (F (s t)) = 0 ∧
          (0 < t → free (s t))) ∧
        Set.MapsTo (proj ∘ s) (Set.Iic d) M ∧ Set.InjOn (proj ∘ s) (Set.Iic d) ∧
        IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d} ∧
        ∃ e : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d},
          ∀ t, (e t).val.val = proj (s t.val) := cut_last_on_the_selected_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc
