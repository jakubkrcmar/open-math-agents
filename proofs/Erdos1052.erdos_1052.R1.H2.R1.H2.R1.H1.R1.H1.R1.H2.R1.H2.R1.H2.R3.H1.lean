import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3

/-!
# The sparse repeated-prime branch with 524287

This proves the companion case in @mattdorman's reduction #43304.
We use its fixed prime paths and endpoint thresholds, and @jaredwilder's
cardinality bound (#48188). A joint bound on cardinality and reciprocal
mass, a finite check through 128 million and tighter estimates on six
path endpoints prove that unitary abundancy is strictly below two.
The proof allows 524287 to be either simple or repeated.
-/

namespace SparseRows

def scale : ℕ := 100000000

def primorial : ℕ := 4896276102859770907628346219472911272799199215141006617634026404833127994562227368519449842474525594405309103282576560547825876921499968977266062117656123668801654052866888374037023607717443175954363902211123773347899141753208096582743696974490521084428565496385949936420625535883678255771145326581875736662929227329911194213592869022683290171491591894285004785384943016539091431215108681706221590064338219807356852136179452626728529347098850257041876089247651833483813060941094839654560990000413943546414648335455310254579567293846028108460763435819310345189933235960157121833030490862845910785084464341417602414492954693666836672324178720325933886719784902174313875364172187520170627925960843778043422224472321725374420162126232922356104190832143681024475797199538911079875786491919021580829660224246719786083275224858211862855129488710824809433001855216555021241721936710066822821521907165987055317331844831803415877224851526022803603197416248292554825806419445539435119871868138183845452316703473476844532237269660358009966903283918045670701803503961248971233586259655322344889792763211883490940247160356886297004234530477046385594899697014769800424590785691323716909354976552810860335500131080054761446636911536822192397044750963425950900723281067425215965224038758751257877427765906848386349578048067626438237098883243218087226912576771761363521467851678236810039865526788021687729416480178359912729307146026110385242121032886220639892689882293029239755279909100934429375227753054341653505496881758549208670624301755702253325156684294021927767926813780649153878174071386661728286278757197314711964467466866680010283960717996970206326753147319343493130717942209067856168748875817842346005028108099158833290916726751066933056349441143359179966427370922429807421606684097019663484188718281852203857129507203807848426635038060447706542274077823894325913701157017483816351734958604610496816190978539493512156379424747974894847835372179216455719030264639527524083659884607956497521061775370285953838873112070733345067562962294260590849964500467184531658405885845921668109554172998974898116951785037495923098326938653896020978044211847447461106175333788012857174136283374268530531473068944331263347254525668575420974327778119941203410092909855139917238799743836756136798547526624740899414862351315239778467816335190322896033903191278563815361604470525889324258905323700151477468624658709495063902339009913571278767893128033886011792956257764713293894314301435740123824778431687684000734796250902086781497932948940935110677599134061250917266169561359838053364409417839391771193589016972178617522455786074396438533874255408037655016975407443860127933280366936798622597655537344379606376572677203860937542338570447789919388748469459401836256091093607628225608432407337671130218632365227654677918682639974470152842974777507239472849645612652994539157158421491562731726846479277138142720895142301645569907473534797246460846591302447187027366619408054202839333451355669242150095363516451505945785660548771709197480996778611719632393006199368412313072835551726827936378827625428317236144761744888940727360862097465786611771821773605997066035291751758425533241713170428744383691998664922382937279682310312476424363919809614354407135291752184644582632581171288712689675597211542033429831955278416394691388558569324305662011416129589720088880919675463950968898451091376747275414075622420465858810350327348838326202376563747868041143469832936021468924160783683064008483317670595758390348333862035876119078773440265697534590940467420312767872697796272182909165759447350283619751479398772664514898397686852902580508574227567297206465784847453598642063206630055701672729856357484499189591528217296107978743271931853010168476412839572946563114716822506853443164805016971500099497756149796530683834424227219895562788683096933504588804566175666888469333032473780366098734119351684280193052639238833964991848938937972865800341868484267678110007028741406602003194705190732207867673992515209719566715066228376544798416366170092405354174217463207183771361280537798358022164181598054786084979625719949760617801400364192136199945003012687941026505523599335814414806801474887684981467230925952801860854661946100169580369239048732792745535106575134609402082824939485602097140720593773858795384646951677262656546524664454438411969357245894154198471753734441737741850995975594804102637101979884679361236516179168483640334280084622340499699943218509814172181124451841957840870985920945706024458688453161908317120307429216663994449997668863217270096147584883226310003904859408370514008405023547599840368429421603808013204087738262084563999853654024785245703139210211995290987604806324158869554856437200432849656743124208884360779664404679743765936544918549592719907604453921086236853260515949342289386220139860739765057569803030668069127227304963014143870899338295429635422731881664164138125615614169007320404131651361092341590027060470451152148176044225242329421479386236835563153199792983624711911963206180843778473432833513789254115356631355433357875888147773924389138669188283772511997154636418677062172579053476115210261296191650099743513689313307223626417092749155070059016641846319555372744112765765944014841242982909033539373200799164961072575884661468854920871807906732057568064796465039019535527369895719227355210995039031807094600269020711501997455521022682943742021925927724679596491203974196717772948686436075590129334862942504126181788631489074747782354344949012471304610532755752668728776300521258055569817588513555302225099956123933335959966718087466073673014752289227621637628091417034099082196857508998591597816603116251089623067348919249437719409512568284107742096795418488905007941941969662540679332770665398473125555266731886506806319553305950021137527187860063893444397199875163215491636975359990696025059079065069272940129328556723781555406069774454019192108735434116603518985827473760516733862934205232240216143498005065399542920841856252606046879489917032415185358764863356926541560795265830617609325950876976579202310761109638527250128529882858784576426922507743334692197456822798793358782103494076858707221656191569301708931722891829265783067109990741382765534008905196229348034790280510440710384245714761299109063018219708311099286824613080557098765253266139345855629896398910854116203879833500706265071515399981758586135270984405859636251525212381413465803585036174522349499808127845627777951561669538246013475458743225802204076453147108268026378014773505238971503570773416757123708854488046761846641722719387841152292783446030521517549435787374949357463455888209459427774482400798720965491196543486469386945401511887042899855170187338660905596281333141219454147316401580890803417588275485121588354904752653751392973306529983583517927936509796722986699943489791930186328550969050730812634273366214609897559305570702706666574890747252404840700793978285674851796943481988914626209826483935869568762448144190947739438564581356608435146283190614627523148249882107329088653189199199144522157024520713721335606378624919671667770916002776627001014357823148753361900471240205194686451651991423357324900915385010919770444532029014472725293914018937177350579356522162279689860249052807571532324884249312567616340972749478208587655470723170645615808873813901722558591618721524833813009704034805583456940682214936136001681783742048561933138999361039377030218193097729052946877146333816296802540195573693678447315903098813555980044460874907862208760754664417972551604656968647881721568430317311046723043281294157488647900952090390612376768597946629642216563300956407273125591897722869140233518698436221241388239069886890888314530238306177337459815712836162577519930877464915836070424864182792336954453150998384112231299656912892944186986292668530647584933721184958194669362852645447506775929820185297025276077381046507547901770679772944221556228748279047943884144559430047573332752805604240655897209693576201222498880076152961218766523818407407378085347974005243565900100676994207894763298501573186857463188753183944169796235023096124234599272332678885789302895030690479849125302279921338335057983974109157555238804889218463917888792187908289687019752122726646237692120869985086290576987219046411115141512470246179917899288969461144498658892176357845035355321711637918767431717942045262978593868679936073179787090439923005934272946526328270600354651151830616121411468804331282906508788277396675478357854768310798340961678212123259570087995723043242882564654304701748858627604114771437829314323911322241140106063704486195355979111060329889473539997516602310582442895825970991298367287311254032694450948001485658135272252977064054934281322153475952755974885327070220590151217810603944049343330759773660633228147165748433778680346926223402915473228125352124754338804682169731342208034877001339800236243880371694140659559852931859077998067363604335342084580710207882870831294976593939987564277110313576759606974374448121491949826356630653821881598749862498490938818287325249407843475879320965155996887353614760252918369273742923640858700550368294389378894737165066800131512853972933195545684635020027366817334137045910225819353727713415130778771918648474886650764648801203230498160601560978531939194352977813427794771422526837602572681785107409998865780472011373405096702216861187775068349682033284578160526880476178547830521510252783295706994789531586668499702464642648682242452233535404433135272315836354585022958647710808199164778667174159520524788102230103835143936447601791157882582399634076012299826464181705827464594984132639103826951760270504168719521513615591518044386287561154928388119553919404403679114875853950811147689216981260495801946425879568524847928807319459803730281104149576159139110025631937794647037590094428130125463940659915511391481460315786843289623703436740118519223090867734162800604354019349384911738418344242726253752204330196571721695420042196464642188270620733239251609089926368760713739271974135315679596056137334607564274483877753036172100979015466066149763831493936502914732880611332768308675053381973708512113500311781527952256016826571941864920464986892074332164375589255162778600758096562723055048716282679140983794390339192259824630437765521693390983298378525453370837823130314271388758862516804477438235505947124018847373029750024952604200562005304687667091116714413825581596230594715363647783361119982411109932288232285860207114906018877007258918265503768657883043364458965895093873563882621781853434292868281842925768257915717139540376215294925190296496312251573964535341094711278177365235986554369439340918353505481077958629867296579442014918120420331291224158228606062916483663492633272352370182789393437804354898857587305541091448464052083775445977762890824528779153911463245333391430646092463927471000881384272080270988596028443612847714101428965590

def possible (n : ℕ) : Bool := primorial.gcd n == 1

def ceil (n d : ℕ) := (n+d-1)/d

def path (depth : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun q => ceil (2*scale*q) (q-1))
    (fun _ recur q => if 10^12 < q then ceil (2*scale*q) (q-1) else
      let candidate (m : ℕ) := let r := m*q-1
        if possible r then ceil ((q+1)*recur r) r else 0
      scale + max (ceil (2*scale*(q+1)) (128*q-2)) (max (candidate 2) (max (candidate 8) (candidate 32)))) depth

def row (z : ℕ) : ℕ :=
    let v := (if z%3=1 then 2 else 4)*z
    (([1,4,16,64,256] : List ℕ).map fun j =>
      let q := j*v-1
      if possible q then ceil (z*path 5 q) q else 0).sum
      + ceil (8*z*scale) (3*(1024*v-2))

def cap (z : ℕ) : ℕ := if z = 35311 then 111588861 else if z = 212851 then 112825954 else if z = 451411 then 114699509 else if z = 588871 then 113521482 else if z = 891481 then 113778552 else if z = 1287541 then 116805469 else if z = 2131141 then 114003548 else if z = 2240941 then 112825568 else if z = 2680261 then 113023923 else if z = 4481881 then 114638384 else if z = 4650901 then 110653073 else 110000000

def delta (z : ℕ) : ℕ := ceil ((cap z-110000000)*10000) z

def residues : List ℕ := [19,79,199,241,289,331,409,439,481,499,541,619,661,709,751,829,859,871,901,961,1039,1069,1081,1171,1279,1291,1321,1339,1489,1501,1531,1669,1699,1741,1759,1801,1951,2089,2131,2161,2179,2221]

def four (z : ℕ) : ℕ := z*(2*z-1)*(4*z-3)*(8*z-1)

def test (z : ℕ) : Bool := z ≤ 25000 || 8000000 < z || !possible (four z) || decide (row z ≤ cap z)

def block (r offset count : ℕ) : Bool :=
    (List.range count).all fun i => test (2310*(offset+i)+r)

end SparseRows

namespace SparseRows

set_option maxRecDepth 90000 in
set_option maxHeartbeats 6000000 in
theorem possible_prime {p : ℕ} (hp : p.Prime) (hl : 25000 ≤ p) : possible p = true := by
  have cert : primorial ∣ Nat.factorial 24989 := by decide +kernel
  have cop : p.Coprime primorial := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := hp.dvd_factorial.mp (h.trans cert)
    omega)
  exact beq_iff_eq.mpr cop.symm

private theorem wheel_cover {z : ℕ} (hz : 25000 < z) (h6 : z%6=1)
    (hg : possible (four z) = true) : z%2310 ∈ residues := by
  let r := z%2310
  have hv : (four z).Coprime primorial := (show Nat.Coprime primorial (four z) from beq_iff_eq.mp hg).symm
  have hv' := Nat.Coprime.coprime_dvd_right (n:=2310) (by decide +kernel : 2310 ∣ primorial) hv
  have e : Nat.ModEq 2310 z r := (Nat.mod_modEq z 2310).symm
  have shift (a b : ℕ) (hb : b ≤ a*z) (hc : b ≤ 2310) :
      Nat.ModEq 2310 (a*z-b) (a*r+(2310-b)) := by
    calc
      a*z-b ≡ (a*z-b)+2310 [MOD 2310] := Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl
      _ = a*z+(2310-b) := by omega
      _ ≡ a*r+(2310-b) [MOD 2310] := (e.mul_left a).add_right _
  have ep := ((e.mul (shift 2 1 (by omega) (by decide))).mul (shift 4 3 (by omega) (by decide))).mul
               (shift 8 1 (by omega) (by decide))
  have eg : (r*(2*r+2309)*(4*r+2307)*(8*r+2309)).gcd 2310 = 1 :=
    (ep.gcd_eq).symm.trans hv'
  have hscreen : (List.range 2310).all (fun j => decide (j%6≠1 ∨
      (j*(2*j+2309)*(4*j+2307)*(8*j+2309)).gcd 2310 ≠ 1 ∨ j∈residues)) = true := by decide +kernel
  have hr : r<2310 := Nat.mod_lt _ (by decide)
  have h6' : r%6=1 := Eq.trans (show r%6=z%6 from (e.of_dvd (by decide : 6 ∣ 2310)).symm) h6
  have he := List.all_eq_true.mp hscreen r (List.mem_range.mpr hr)
  simpa only [decide_eq_true_eq, h6', eg, ne_self_iff_false, false_or] using he

theorem checked_four_row (checked : residues.all (fun r => block r 0 3464) = true)
    {z : ℕ} (lo : 25000 < z) (hi : z ≤ 8000000) (h6 : z%6=1)
    (h4 : possible (four z) = true) : row z ≤ cap z := by
  have hb := List.all_eq_true.mp checked (z%2310) (wheel_cover lo h6 h4)
  have hk : z/2310 < 3464 := by omega
  have ht := List.all_eq_true.mp hb (z/2310) (List.mem_range.mpr hk)
  have restore : 2310*(0+z/2310)+z%2310 = z := by omega
  simpa only [restore, test, Nat.not_le_of_gt lo, Nat.not_lt.mpr hi, decide_false, h4,
    Bool.not_true, Bool.false_or, decide_eq_true_eq] using ht

end SparseRows

namespace SparsePresentRows
open SparseRows

def surcharge (z : ℕ) : ℕ := if z=35311 then 23447 else if z=212851 then 60577 else if z=451411 then 69160 else if z=588871 then 32610 else if z=891481 then 23841 else if z=1287541 then 39488 else if z=2131141 then 10029 else if z=2240941 then 4197 else if z=2680261 then 3967 else if z=4481881 then 5284 else if z=38921011 then 203 else 0

def smallWheel : ℕ := 998081369673384599460217379797297

def check (z : ℕ) : Bool :=
  z ≤ 25000 || 128000000 < z || smallWheel.gcd (four z) != 1 || !possible (four z) ||
    decide (40000*row z ≤ 4460000000000 + 6875*z + 4*z*surcharge z)

def page (r j : ℕ) : Bool := (List.range 1024).all fun k => check (2310*(1024*j+k)+r)

def audit (r : ℕ) : Bool := (List.range 55).all fun j => page r j

end SparsePresentRows

namespace SparsePresentMissing
open SparseRows

private theorem ceil_le {n d b : ℕ} (hd : 0 < d) (h : n ≤ b*d) : ceil n d ≤ b := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  omega

private theorem ratio_bound {z m k a b c : ℕ} (hz : 25000 ≤ z)
    (hd : b < a*25000) (slope : m ≤ k*a) (base : m*25000+c ≤ k*(a*25000-b)) :
    ceil (m*z+c) (a*z-b) ≤ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [Nat.mul_add, Nat.mul_add, Nat.sub_add_comm (by omega : b ≤ a*25000)]
  apply ceil_le (by omega)
  rw [Nat.mul_add]
  have sl := Nat.mul_le_mul_right n slope
  nlinarith only [base, sl]

private theorem raw_le (q : ℕ) (hq : 25000 ≤ q) : ceil (2*scale*q) (q-1) ≤ 200020000 := by
    simpa only [scale, Nat.add_zero, Nat.one_mul] using
      (ratio_bound (m:=200000000) (k:=200020000) (a:=1) (b:=1) (c:=0) hq (by decide) (by decide) (by decide))

private theorem bounded_path (d q : ℕ) (hq : 25000 ≤ q) : path d q ≤ 200020000 := by
  induction d generalizing q with
  | zero => exact raw_le q hq
  | succ d ih =>
    change (if 10^12<q then _ else _) ≤ _
    split
    · exact raw_le q hq
    · have tail : ceil (2*scale*(q+1)) (128*q-2) ≤ 100020000 := by
        simpa only [scale, Nat.mul_add, Nat.mul_one] using
          (ratio_bound (m:=200000000) (k:=100020000) (a:=128) (b:=2) (c:=200000000) hq (by decide) (by decide) (by decide))
      have cand (m : ℕ) (hm : 2 ≤ m) :
          (if possible (m*q-1) then ceil ((q+1)*path d (m*q-1)) (m*q-1) else 0) ≤ 100020000 := by
        split
        · have hr : 2*q ≤ m*q := Nat.mul_le_mul_right q hm
          have r0 : 25000 ≤ m*q-1 := by omega
          apply ceil_le (by omega)
          calc
            (q+1)*path d (m*q-1) ≤ (q+1)*200020000 := Nat.mul_le_mul_left _ (ih _ r0)
            _ ≤ 100020000*(m*q-1) := by omega
        · omega
      have endCap : max (ceil (2*scale*(q+1)) (128*q-2)) _ ≤ 100020000 :=
        max_le tail (max_le (cand 2 (by decide)) (max_le (cand 8 (by decide)) (cand 32 (by decide))))
      exact Nat.add_le_add_left endCap scale

private theorem path_missing_double {q : ℕ} (hq : 25000 ≤ q) (hbig : q ≤ 10^12)
    (hfail : possible (2*q-1) = false) : path 5 q ≤ 125020000 := by
  change (if 10^12<q then _ else _) ≤ _
  rw [if_neg (by omega : ¬ 10^12<q)]
  have tail : ceil (2*scale*(q+1)) (128*q-2) ≤ 25020000 := by
    simpa only [scale, Nat.mul_add, Nat.mul_one] using
      (ratio_bound (m:=200000000) (k:=25020000) (a:=128) (b:=2) (c:=200000000) hq (by decide) (by decide) (by decide))
  have cand (m : ℕ) (hm : 8 ≤ m) :
      (if possible (m*q-1) then ceil ((q+1)*path 4 (m*q-1)) (m*q-1) else 0) ≤ 25020000 := by
    split
    · have hr : 8*q ≤ m*q := Nat.mul_le_mul_right q hm
      have r0 : 25000 ≤ m*q-1 := by omega
      apply ceil_le (by omega)
      calc
        (q+1)*path 4 (m*q-1) ≤ (q+1)*200020000 := Nat.mul_le_mul_left _ (bounded_path 4 _ r0)
        _ ≤ 25020000*(m*q-1) := by omega
    · omega
  have cap : max (ceil (2*scale*(q+1)) (128*q-2)) _ ≤ 25020000 :=
    max_le tail (max_le (by simpa only [hfail, Bool.false_eq_true, if_false] using (Nat.zero_le 25020000))
      (max_le (cand 8 (by decide)) (cand 32 (by decide))))
  change scale + max (ceil (2*scale*(q+1)) (128*q-2)) (max (if possible (2*q-1) then ceil ((q+1)*path 4 (2*q-1)) (2*q-1) else 0) (max (if possible (8*q-1) then ceil ((q+1)*path 4 (8*q-1)) (8*q-1) else 0) (if possible (32*q-1) then ceil ((q+1)*path 4 (32*q-1)) (32*q-1) else 0))) ≤ 125020000
  simp only [hfail, Bool.false_eq_true, if_false]
  exact Nat.add_le_add_left cap scale

private theorem row_bounds2 (z : ℕ) (hz : 25000 ≤ z) :
(if possible (2*z-1) then ceil (z*path 5 (2*z-1)) (2*z-1) else 0) ≤ 100012001 ∧
    (if possible (8*z-1) then ceil (z*path 5 (8*z-1)) (8*z-1) else 0) ≤ 25002626 ∧
    (if possible (32*z-1) then ceil (z*path 5 (32*z-1)) (32*z-1) else 0) ≤ 6250633 ∧
    (if possible (128*z-1) then ceil (z*path 5 (128*z-1)) (128*z-1) else 0) ≤ 1562657 ∧
    (if possible (512*z-1) then ceil (z*path 5 (512*z-1)) (512*z-1) else 0) ≤ 390665 ∧
    ceil (8*z*scale) (3*(2048*z-2)) ≤ 130209 := by
  have atom (w k : ℕ) (hw : 2 ≤ w) (slope : 200020000 ≤ k*w) (base : 200020000*25000 ≤ k*(w*25000-1)) :
    (if possible (w*z-1) then ceil (z*path 5 (w*z-1)) (w*z-1) else 0) ≤ k := by
    split
    · have hr : 2*z ≤ w*z := Nat.mul_le_mul_right z hw
      apply ceil_le (by omega)
      have bnd := bounded_path 5 (w*z-1) (by omega)
      have core : 200020000*z ≤ k*(w*z-1) := by
        obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hz
        subst z
        rw [Nat.mul_add, Nat.mul_add, Nat.sub_add_comm (by nlinarith : 1 ≤ w*25000), Nat.mul_add]
        have mult := Nat.mul_le_mul_right n slope
        nlinarith only [base,mult]
      exact (Nat.mul_le_mul_left z bnd).trans (by simpa only [Nat.mul_comm z 200020000] using core)
    · omega
  refine ⟨atom 2 100012001 (by decide) (by decide) (by decide),atom 8 25002626 (by decide) (by decide) (by decide),atom 32 6250633 (by decide) (by decide) (by decide),atom 128 1562657 (by decide) (by decide) (by decide),atom 512 390665 (by decide) (by decide) (by decide), ?_⟩
  have hd : 3*(2048*z-2) = 6144*z-6 := by omega
  rw [hd]
  simpa only [scale, Nat.add_zero, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (ratio_bound (m:=800000000) (k:=130209) (a:=6144) (b:=6) (c:=0) hz (by decide) (by decide) (by decide))

private theorem row_bounds4 (z : ℕ) (hz : 25000 ≤ z) :
(if possible (4*z-1) then ceil (z*path 5 (4*z-1)) (4*z-1) else 0) ≤ 50005501 ∧
    (if possible (16*z-1) then ceil (z*path 5 (16*z-1)) (16*z-1) else 0) ≤ 12501282 ∧
    (if possible (64*z-1) then ceil (z*path 5 (64*z-1)) (64*z-1) else 0) ≤ 3125315 ∧
    (if possible (256*z-1) then ceil (z*path 5 (256*z-1)) (256*z-1) else 0) ≤ 781329 ∧
    (if possible (1024*z-1) then ceil (z*path 5 (1024*z-1)) (1024*z-1) else 0) ≤ 195333 ∧
    ceil (8*z*scale) (3*(4096*z-2)) ≤ 65105 := by
  have atom (w k : ℕ) (hw : 2 ≤ w) (slope : 200020000 ≤ k*w) (base : 200020000*25000 ≤ k*(w*25000-1)) :
    (if possible (w*z-1) then ceil (z*path 5 (w*z-1)) (w*z-1) else 0) ≤ k := by
    split
    · have hr : 2*z ≤ w*z := Nat.mul_le_mul_right z hw
      apply ceil_le (by omega)
      have bnd := bounded_path 5 (w*z-1) (by omega)
      have core : 200020000*z ≤ k*(w*z-1) := by
        obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hz
        subst z
        rw [Nat.mul_add, Nat.mul_add, Nat.sub_add_comm (by nlinarith : 1 ≤ w*25000), Nat.mul_add]
        have mult := Nat.mul_le_mul_right n slope
        nlinarith only [base,mult]
      exact (Nat.mul_le_mul_left z bnd).trans (by simpa only [Nat.mul_comm z 200020000] using core)
    · omega
  refine ⟨atom 4 50005501 (by decide) (by decide) (by decide),atom 16 12501282 (by decide) (by decide) (by decide),atom 64 3125315 (by decide) (by decide) (by decide),atom 256 781329 (by decide) (by decide) (by decide),atom 1024 195333 (by decide) (by decide) (by decide), ?_⟩
  have hd : 3*(4096*z-2) = 12288*z-6 := by omega
  rw [hd]
  simpa only [scale, Nat.add_zero, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (ratio_bound (m:=800000000) (k:=65105) (a:=12288) (b:=6) (c:=0) hz (by decide) (by decide) (by decide))

private theorem row_as_two {z : ℕ} (hm : z%3=1) :
    row z = (if possible (2*z-1) then ceil (z*path 5 (2*z-1)) (2*z-1) else 0)+(if possible (8*z-1) then ceil (z*path 5 (8*z-1)) (8*z-1) else 0)+(if possible (32*z-1) then ceil (z*path 5 (32*z-1)) (32*z-1) else 0)+(if possible (128*z-1) then ceil (z*path 5 (128*z-1)) (128*z-1) else 0)+(if possible (512*z-1) then ceil (z*path 5 (512*z-1)) (512*z-1) else 0)+ceil (8*z*scale) (3*(2048*z-2)) := by
  simp only [row, hm, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.one_mul, ← Nat.mul_assoc, Nat.add_assoc, show 4*2=8 by decide, show 16*2=32 by decide, show 64*2=128 by decide, show 256*2=512 by decide, show 1024*2=2048 by decide]

private theorem row_as_four {z : ℕ} (hm : z%3≠1) :
    row z = (if possible (4*z-1) then ceil (z*path 5 (4*z-1)) (4*z-1) else 0)+(if possible (16*z-1) then ceil (z*path 5 (16*z-1)) (16*z-1) else 0)+(if possible (64*z-1) then ceil (z*path 5 (64*z-1)) (64*z-1) else 0)+(if possible (256*z-1) then ceil (z*path 5 (256*z-1)) (256*z-1) else 0)+(if possible (1024*z-1) then ceil (z*path 5 (1024*z-1)) (1024*z-1) else 0)+ceil (8*z*scale) (3*(4096*z-2)) := by
  simp only [row, hm, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.one_mul, ← Nat.mul_assoc, Nat.add_assoc, show 4*4=16 by decide, show 16*4=64 by decide, show 64*4=256 by decide, show 256*4=1024 by decide, show 1024*4=4096 by decide]

theorem row_nonone {z : ℕ} (hz : 25000 ≤ z) (hm : z%3≠1) : row z ≤ 110000000 := by
  obtain ⟨A,B,C,D,E,F⟩ := row_bounds4 z hz
  rw [row_as_four hm]
  omega

theorem row_missing {z : ℕ} (hz : 25000 ≤ z) (hi : z ≤ 128000000) (hm : z%3=1)
    (pz : possible z = true) (hf : possible (four z) = false) : row z ≤ 110000000 := by
  obtain ⟨A,B,C,D,E,F⟩ := row_bounds2 z hz
  rw [row_as_two hm]
  by_cases h₂ : possible (2*z-1) = true
  · by_cases h₈ : possible (8*z-1) = true
    · have h₄ : possible (4*z-3) = false := by
        by_contra! h
        have cz : primorial.Coprime z := beq_iff_eq.mp pz
        have c₂ : primorial.Coprime (2*z-1) := beq_iff_eq.mp h₂
        have filled : possible (4*z-3) = true := by
          cases hx : possible (4*z-3) with
          | false => exact (h hx).elim
          | true => rfl
        have c₄ : primorial.Coprime (4*z-3) := beq_iff_eq.mp filled
        have c₈ : primorial.Coprime (8*z-1) := beq_iff_eq.mp h₈
        have all4 : possible (four z) = true := beq_iff_eq.mpr (((cz.mul_right c₂).mul_right c₄).mul_right c₈)
        simp [all4] at hf
      have e : 2*(2*z-1)-1 = 4*z-3 := by omega
      have reduced := path_missing_double (q:=2*z-1) (by omega) (by omega) (by simpa only [e] using h₄)
      have first : ceil (z*path 5 (2*z-1)) (2*z-1) ≤ 62520000 := by
        apply ceil_le (by omega)
        calc
          z * path 5 (2*z-1) ≤ z*125020000 := Nat.mul_le_mul_left _ reduced
          _ ≤ _ := by omega
      simp only [h₂, if_true]
      omega
    · simp only [h₈, Bool.false_eq_true, if_false]
      omega
  · simp only [h₂, Bool.false_eq_true, if_false]
    omega

end SparsePresentMissing

namespace SparsePresentRows
open SparseRows
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok19 : audit 19 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok79 : audit 79 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok199 : audit 199 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok241 : audit 241 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok289 : audit 289 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok331 : audit 331 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok409 : audit 409 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok439 : audit 439 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok481 : audit 481 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok499 : audit 499 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok541 : audit 541 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok619 : audit 619 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok661 : audit 661 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok709 : audit 709 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok751 : audit 751 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok829 : audit 829 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok859 : audit 859 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok871 : audit 871 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok901 : audit 901 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok961 : audit 961 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1039 : audit 1039 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1069 : audit 1069 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1081 : audit 1081 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1171 : audit 1171 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1279 : audit 1279 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1291 : audit 1291 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1321 : audit 1321 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1339 : audit 1339 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1489 : audit 1489 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1501 : audit 1501 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1531 : audit 1531 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1669 : audit 1669 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1699 : audit 1699 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1741 : audit 1741 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1759 : audit 1759 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1801 : audit 1801 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok1951 : audit 1951 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok2089 : audit 2089 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok2131 : audit 2131 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok2161 : audit 2161 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok2179 : audit 2179 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem ok2221 : audit 2221 = true := by decide +kernel
private theorem combine (f : ℕ → Bool)
    (h19 : f 19=true)
    (h79 : f 79=true)
    (h199 : f 199=true)
    (h241 : f 241=true)
    (h289 : f 289=true)
    (h331 : f 331=true)
    (h409 : f 409=true)
    (h439 : f 439=true)
    (h481 : f 481=true)
    (h499 : f 499=true)
    (h541 : f 541=true)
    (h619 : f 619=true)
    (h661 : f 661=true)
    (h709 : f 709=true)
    (h751 : f 751=true)
    (h829 : f 829=true)
    (h859 : f 859=true)
    (h871 : f 871=true)
    (h901 : f 901=true)
    (h961 : f 961=true)
    (h1039 : f 1039=true)
    (h1069 : f 1069=true)
    (h1081 : f 1081=true)
    (h1171 : f 1171=true)
    (h1279 : f 1279=true)
    (h1291 : f 1291=true)
    (h1321 : f 1321=true)
    (h1339 : f 1339=true)
    (h1489 : f 1489=true)
    (h1501 : f 1501=true)
    (h1531 : f 1531=true)
    (h1669 : f 1669=true)
    (h1699 : f 1699=true)
    (h1741 : f 1741=true)
    (h1759 : f 1759=true)
    (h1801 : f 1801=true)
    (h1951 : f 1951=true)
    (h2089 : f 2089=true)
    (h2131 : f 2131=true)
    (h2161 : f 2161=true)
    (h2179 : f 2179=true)
    (h2221 : f 2221=true)
    : residues.all f=true := by
  simp only [residues,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨h19,h79,h199,h241,h289,h331,h409,h439,h481,h499,h541,h619,h661,h709,h751,h829,h859,h871,h901,h961,h1039,h1069,h1081,h1171,h1279,h1291,h1321,h1339,h1489,h1501,h1531,h1669,h1699,h1741,h1759,h1801,h1951,h2089,h2131,h2161,h2179,h2221⟩

theorem all_rows : residues.all audit = true :=
  combine audit ok19 ok79 ok199 ok241 ok289 ok331 ok409 ok439 ok481 ok499 ok541 ok619 ok661 ok709 ok751 ok829 ok859 ok871 ok901 ok961 ok1039 ok1069 ok1081 ok1171 ok1279 ok1291 ok1321 ok1339 ok1489 ok1501 ok1531 ok1669 ok1699 ok1741 ok1759 ok1801 ok1951 ok2089 ok2131 ok2161 ok2179 ok2221

end SparsePresentRows

namespace SparsePresentRows
open SparseRows
private theorem wheel_cover {z : ℕ} (hz : 25000 < z) (h6 : z%6=1)
    (hg : possible (four z) = true) : z%2310 ∈ residues := by
  let r := z%2310
  have hv : (four z).Coprime SparseRows.primorial := (show Nat.Coprime SparseRows.primorial (four z) from beq_iff_eq.mp hg).symm
  have hv' := Nat.Coprime.coprime_dvd_right (n:=2310) (by decide +kernel : 2310 ∣ SparseRows.primorial) hv
  have e : Nat.ModEq 2310 z r := (Nat.mod_modEq z 2310).symm
  have shift (a b : ℕ) (hb : b ≤ a*z) (hc : b ≤ 2310) :
      Nat.ModEq 2310 (a*z-b) (a*r+(2310-b)) := by
    calc
      a*z-b ≡ (a*z-b)+2310 [MOD 2310] := Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl
      _ = a*z+(2310-b) := by omega
      _ ≡ a*r+(2310-b) [MOD 2310] := (e.mul_left a).add_right _
  have ep := ((e.mul (shift 2 1 (by omega) (by decide))).mul (shift 4 3 (by omega) (by decide))).mul
               (shift 8 1 (by omega) (by decide))
  have eg : (r*(2*r+2309)*(4*r+2307)*(8*r+2309)).gcd 2310 = 1 :=
    (ep.gcd_eq).symm.trans hv'
  have hscreen : (List.range 2310).all (fun j => decide (j%6≠1 ∨
      (j*(2*j+2309)*(4*j+2307)*(8*j+2309)).gcd 2310 ≠ 1 ∨ j∈residues)) = true := by decide +kernel
  have hr : r<2310 := Nat.mod_lt _ (by decide)
  have h6' : r%6=1 := Eq.trans (show r%6=z%6 from (e.of_dvd (by decide : 6 ∣ 2310)).symm) h6
  have he := List.all_eq_true.mp hscreen r (List.mem_range.mpr hr)
  simpa only [decide_eq_true_eq, h6', eg, ne_self_iff_false, false_or] using he


private theorem eligible_screen {z : ℕ} (hf : possible (four z)=true) : smallWheel.gcd (four z)=1 := by
  have hd : smallWheel∣SparseRows.primorial := by decide +kernel
  have hc : SparseRows.primorial.Coprime (four z) := beq_iff_eq.mp hf
  exact hc.coprime_dvd_left hd

private theorem four_bound (numeric : residues.all audit=true) {z : ℕ} (lo : 25000<z)
    (hi : z≤128000000) (h6 : z%6=1) (hf : possible (four z)=true) :
    40000*row z ≤ 4460000000000 + 6875*z + 4*z*surcharge z := by
  have h := List.all_eq_true.mp numeric (z%2310) (wheel_cover lo h6 hf)
  have hj : (z/2310)/1024<55 := by omega
  have hblock := List.all_eq_true.mp h ((z/2310)/1024) (List.mem_range.mpr hj)
  have htest := List.all_eq_true.mp hblock (z/2310%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have restore : 2310 * (1024 * (z / 2310 / 1024) + z / 2310 % 1024) + z % 2310 = z := by omega
  simpa only [restore,check, Nat.not_le_of_gt lo, Nat.not_lt.mpr hi, decide_false, hf, eligible_screen hf,
    show ((1:ℕ) != 1) = false by decide, Bool.not_true, Bool.false_or, decide_eq_true_eq] using htest

theorem charge_of_audit (numeric : residues.all audit=true) {z : ℕ} (hz : z.Prime) (lo : 25000<z) (hi : z≤128000000) :
    (row z : ℚ)/(100000000*(z:ℚ)) ≤ (223/200)/(z:ℚ) + 11/6400000000 + (surcharge z:ℚ)/1000000000000 := by
  have hh : 40000*row z ≤ 4460000000000 + 6875*z + 4*z*surcharge z := by
    by_cases hm : z%3=1
    · by_cases h4 : possible (four z)=true
      · have ho : z%2=1 := (hz.eq_two_or_odd).resolve_left (by omega)
        exact four_bound numeric lo hi (by omega) h4
      · have hr := SparsePresentMissing.row_missing lo.le hi hm (possible_prime hz lo.le)
          (by cases e : possible (four z) <;> simp_all)
        omega
    · have hr := SparsePresentMissing.row_nonone lo.le hm
      omega
  have hc : (40000:ℚ)*(row z:ℚ) ≤ 4460000000000 + 6875*(z:ℚ) + 4*(z:ℚ)*(surcharge z:ℚ) := by exact_mod_cast hh
  have hzq : 0 < (z:ℚ) := by exact_mod_cast hz.pos
  field_simp
  linarith only [hc]

def exceptional : Finset ℕ := {35311,212851,451411,588871,891481,1287541,2131141,2240941,2680261,4481881,38921011}

theorem surcharge_zero {z : ℕ} (h : z∉exceptional) : surcharge z=0 := by
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  simp only [surcharge,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,if_false]

theorem surcharge_sum (S : Finset ℕ) : ∑ z∈S,surcharge z ≤ 272803 := by
  classical
  have total : ∑ z∈exceptional,surcharge z=272803 := by decide +kernel
  calc
    ∑ z∈S,surcharge z = ∑ z∈S∩exceptional,surcharge z := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro z hz hne
      exact surcharge_zero (fun he => hne (Finset.mem_inter.mpr ⟨hz,he⟩))
    _ ≤ ∑ z∈exceptional,surcharge z := Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = 272803 := total

end SparsePresentRows

namespace SparsePresentRows
open SparseRows

theorem charge {z : ℕ} (hz : z.Prime) (lo : 25000<z) (hi : z≤128000000) :
    (row z : ℚ)/(100000000*(z:ℚ)) ≤ (223/200)/(z:ℚ) + 11/6400000000 + (surcharge z:ℚ)/1000000000000 :=
  charge_of_audit all_rows hz lo hi

end SparsePresentRows

namespace SparseWeights

open SparseRows

theorem ceil_upper (n d : ℕ) (hd : 0 < d) :
    n ≤ ceil n d * d := by
  have h := Nat.mod_add_div (n+d-1) d
  have hm := Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm d] at h
  change n ≤ ((n+d-1)/d)*d
  omega

def crude (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)
def raw (d q : ℕ) : ℚ := 1 + (path d q:ℚ)/((scale:ℚ)*q)

def weight : ℕ → ℕ → ℚ
  | 0, q => crude q
  | d+1, q => min (weight d q) (raw (d+1) q)

theorem weight_le_crude (d q : ℕ) : weight d q ≤ crude q := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (min_le_left _ _).trans ih

theorem raw_terminal (d q : ℕ) (hq : 2≤q) (ht : path d q=ceil (2*scale*q) (q-1)) :
    crude q ≤ raw d q := by
  have h := ceil_upper (2*scale*q) (q-1) (by omega)
  rw [← ht] at h
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hc : (2:ℚ)*scale*q ≤ (path d q:ℚ)*(q-1) := by
    have hh : (2:ℚ)*scale*q ≤ (path d q:ℚ)*((q-1:ℕ):ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show 1≤q by omega), Nat.cast_one] using hh
  dsimp only [crude, raw]
  have hs : (scale:ℚ)>0 := by norm_num [scale]
  have hn : (0:ℚ)<q-1 := by linarith
  have hd : (0:ℚ)<scale*q := by positivity
  rw [div_le_iff₀ hn]
  calc
    (q:ℚ)+1 ≤ (q-1)+(path d q:ℚ)*(q-1)/(scale*q) := by
      have hh : (2:ℚ) ≤ (path d q:ℚ)*(q-1)/(scale*q) := by
        rw [le_div_iff₀ hd]
        linarith only [hc]
      linarith
    _ = (1+(path d q:ℚ)/(scale*q))*(q-1) := by ring

theorem weight_le_raw {d k q : ℕ} (hk : k≤d) (hq : 2≤q) :
    weight d q ≤ raw k q := by
  induction d with
  | zero =>
    obtain rfl : k=0 := by omega
    exact raw_terminal 0 q hq rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hk with rfl | hh
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

theorem one_le_path {d q : ℕ} (hq : 2≤q) : scale ≤ path d q := by
  have term : scale ≤ ceil (2*scale*q) (q-1) := by
    have hh := ceil_upper (2*scale*q) (q-1) (by omega)
    have ha : scale*(q-1) ≤ 2*scale*q := by
      calc
        _ ≤ scale*q := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2*(scale*q) := by omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right (ha.trans hh) (by omega)
  cases d with
  | zero => exact term
  | succ d =>
    simp only [path]
    split
    · exact term
    · omega

theorem base (d q : ℕ) (hq : 2≤q) :
    1+1/(q:ℚ) ≤ weight d q ∧ weight d q ≤ crude q := by
  refine ⟨?_,weight_le_crude _ _⟩
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℚ)<q := by linarith
  induction d with
  | zero =>
    change 1+1/(q:ℚ) ≤ ((q:ℚ)+1)/(q-1)
    rw [le_div_iff₀ (by linarith)]
    field_simp
    nlinarith
  | succ d ih =>
    refine le_min ih ?_
    change 1+1/(q:ℚ) ≤ 1+(path (d+1) q:ℚ)/((scale:ℚ)*q)
    gcongr 1
    have hs : (0:ℚ)<scale := by norm_num [scale]
    rw [div_le_div_iff₀ hpos (by positivity)]
    have h : (scale:ℚ) ≤ path (d+1) q := by exact_mod_cast one_le_path (d:=d+1) hq
    nlinarith only [mul_le_mul_of_nonneg_right h hpos.le]

private def candidate (d q m : ℕ) : ℕ :=
  if possible (m*q-1) then ceil ((q+1)*path d (m*q-1)) (m*q-1) else 0

private theorem succ_eq {d q : ℕ} (hq : q ≤ 10^12) :
    path (d+1) q = scale + max (ceil (2*scale*(q+1)) (128*q-2))
        (max (candidate d q 2) (max (candidate d q 8) (candidate d q 32))) := by
  change (if 10^12<q then _ else _) = _
  rw [if_neg (Nat.not_lt.mpr hq)]
  rfl

theorem crude_step {q p : ℕ} (hq : 2≤q) (hp : 2*q≤p+1) :
    (1+1/(q:ℚ))*crude p ≤ crude q := by
  have hq' : (2:ℚ)≤q := by exact_mod_cast hq
  have hp' : (2:ℚ)*q≤p+1 := by exact_mod_cast hp
  have hpos : (0:ℚ)<q := by linarith
  have hd : (0:ℚ)<p-1 := by linarith
  have hdq : (0:ℚ)<q-1 := by linarith
  unfold crude
  calc
    (1+1/(q:ℚ))*(((p:ℚ)+1)/(p-1)) =
        (((q:ℚ)+1)*(p+1))/(q*(p-1)) := by field_simp
    _ ≤ ((q:ℚ)+1)/(q-1) := by
      rw [div_le_div_iff₀ (mul_pos hpos hd) hdq]
      nlinarith [mul_nonneg (show (0:ℚ)≤q+1 by linarith) (show (0:ℚ)≤p+1-2*q by linarith)]

private theorem small_nat {d q p m : ℕ} (hq : q≤10^12) (hp : 0<p)
    (hm : m=2 ∨ m=8 ∨ m=32) (he : p=m*q-1) (hpos : possible p=true) :
    scale*p + (q+1)*path d p ≤ path (d+1) q*p := by
  have h := ceil_upper ((q+1)*path d p) p hp
  have heq : candidate d q m = ceil ((q+1)*path d p) p := by
    simp only [candidate, ←he, hpos, if_true]
  have hh : scale + ceil ((q+1)*path d p) p ≤ path (d+1) q := by
    rw [succ_eq hq, ← heq]
    rcases hm with rfl | rfl | rfl <;> omega
  calc
    scale*p+(q+1)*path d p ≤ scale*p+ceil ((q+1)*path d p) p*p := by omega
    _ = (scale+ceil ((q+1)*path d p) p)*p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh

private theorem small_ineq {d p q : ℕ} (hq : 0<q) (hp : 0<p)
    (h : scale*p + (q+1)*path d p ≤ path (d+1) q*p) :
    (1+1/(q:ℚ))*raw d p ≤ raw (d+1) q := by
  have hs : (0:ℚ)<scale := by norm_num [scale]
  have hp' : (0:ℚ)<p := by exact_mod_cast hp
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have h' : (scale:ℚ)*p+((q:ℚ)+1)*(path d p:ℚ) ≤ (path (d+1) q:ℚ)*p := by exact_mod_cast h
  unfold raw
  field_simp
  linarith only [h']

private theorem large_ineq {d q p : ℕ} (hq : 20699≤q) (hcut : q≤10^12) (hp : 128*q≤p+1) :
    (1+1/(q:ℚ))*crude p ≤ raw (d+1) q := by
  let t := ceil (2*scale*(q+1)) (128*q-2)
  have ht := ceil_upper (2*scale*(q+1)) (128*q-2) (by omega)
  have hle : scale+t ≤ path (d+1) q := by rw [succ_eq hcut]; exact Nat.add_le_add_left (le_max_left _ _) _
  have hnum : scale*(p-1)+2*scale*(q+1) ≤ path (d+1) q*(p-1) := by
    calc
      _ ≤ scale*(p-1)+t*(128*q-2) := Nat.add_le_add_left ht _
      _ ≤ scale*(p-1)+t*(p-1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (scale+t)*(p-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hle
  have hp1 : 1≤p := by omega
  have hnum' : (scale:ℚ)*((p:ℚ)-1)+2*scale*((q:ℚ)+1) ≤ (path (d+1) q:ℚ)*(p-1) := by
    have hcast : (scale:ℚ)*((p-1:ℕ):ℚ)+2*scale*((q:ℚ)+1) ≤ (path (d+1) q:ℚ)*((p-1:ℕ):ℚ) := by exact_mod_cast hnum
    simpa only [Nat.cast_sub hp1,Nat.cast_one] using hcast
  have hs : (0:ℚ)<scale := by norm_num [scale]
  have hq' : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have hp' : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have hd : (0:ℚ)<p-1 := by linarith
  unfold raw crude
  field_simp
  linarith only [hnum']

theorem step (screen : ∀ p : ℕ, p.Prime → 25000≤p → possible p=true)
    (d q p m : ℕ) (hq : 20699≤q) (hpp : p.Prime) (he : p+1=m*q)
    (hm : m=2 ∨ m=8 ∨ m=32 ∨ 128≤ m) :
    (1+1/(q:ℚ))*weight d p ≤ weight d q := by
  have hm2 : 2≤ m := by omega
  have h2p : 2*q ≤ p+1 := he ▸ Nat.mul_le_mul_right _ hm2
  have hp25 : 25000≤p := by omega
  have hfac : (0:ℚ) ≤ 1+1/(q:ℚ) := by positivity
  have hbase := (mul_le_mul_of_nonneg_left (weight_le_crude d p) hfac).trans
    (crude_step (q:=q) (p:=p) (by omega) h2p)
  suffices hh : ∀ k, k≤d → (1+1/(q:ℚ))*weight d p ≤ weight k q from hh d (by omega)
  intro k hk
  induction k with
  | zero => exact hbase
  | succ k ih =>
    refine le_min (ih (by omega)) ?_
    by_cases hc : 10^12<q
    · exact hbase.trans (raw_terminal _ _ (by omega) (by simp only [path,if_pos hc]))
    have hcut : q≤10^12 := by omega
    by_cases hmSmall : m=2 ∨ m=8 ∨ m=32
    · apply (mul_le_mul_of_nonneg_left (weight_le_raw (d:=d) (k:=k) (q:=p) (by omega) (by omega)) hfac).trans
      apply small_ineq (by omega) hpp.pos
      exact small_nat hcut hpp.pos hmSmall (by omega) (screen p hpp hp25)
    · have h : 128≤ m := by omega
      exact (mul_le_mul_of_nonneg_left (weight_le_crude d p) hfac).trans
        (large_ineq hq hcut (he ▸ Nat.mul_le_mul_right _ h))
    
end SparseWeights

/- Reciprocal mass of simple and composite monomials supported on a sparse set. -/

namespace SparseMass

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

theorem simple_sum {N : Finset ℕ} (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000) :
    ∑ z ∈ N, 1/(z:ℚ) ≤ 1/25000 := by
  have h := one_add_sum_le_prod N (fun z => 5/(z:ℚ)) (fun z _ => by positivity)
  have : ∑ z ∈ N, 5/(z:ℚ) = 5 * ∑ z ∈ N, 1/(z:ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem composite_sum {N U : Finset ℕ} (hN : ∀ z∈N, z.Prime ∧ 25000≤z)
    (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hU : ∀ u∈U, 1<u ∧ ¬u.Prime ∧ ∀ p, p.Prime → p∣u → p∈N) :
    ∑ u∈U, 1/(u:ℚ) ≤ 1/25000000 := by
  let X : ℚ := ∑ z∈N, 1/(z:ℚ)
  let Y : ℚ := ∑ z∈N, 1/((z:ℚ)-1)
  let B : ℚ := ∏ z∈N, (z:ℚ)/((z:ℚ)-1)
  have hX : X≤1/25000 := simple_sum hY
  have hXp : 0≤X := Finset.sum_nonneg fun i _ => by positivity
  have hr (z) (hz : z∈N) : (25000:ℚ)≤z := by exact_mod_cast (hN z hz).2
  have hYn : 0≤Y := Finset.sum_nonneg fun z hz => by
    exact div_nonneg zero_le_one (by linarith [hr z hz])
  have hYX : Y ≤ (25000/24999)*X := by
    dsimp only [Y,X]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' := hr z hz
    rw [show (25000/24999:ℚ)*(1/(z:ℚ)) = 25000/(24999*z) by ring]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hB : B ≤ 1+1/24999 := prod_recip_25000 (fun z hz => (hN z hz).2) hY
  have hprod : ∏ z∈N, (1+1/((z:ℚ)-1)) = B := by
    apply Finset.prod_congr rfl
    intro z hz
    have hne : (z:ℚ)-1≠0 := by linarith [hr z hz]
    field_simp
    ring
  have hc := one_sub_sum_mul_prod_le N (fun z : ℕ => 1/((z:ℚ)-1))
    (fun z hz => div_nonneg zero_le_one (by linarith [hr z hz]))
  rw [hprod] at hc
  change (1-Y)*B≤1 at hc
  have hB' : B≤1+(1001/1000)*X := by
    have h1 := mul_le_mul_of_nonneg_left hB hYn
    have h2 := mul_le_mul_of_nonneg_right hYX (by norm_num : (0:ℚ) ≤ 1+1/24999)
    nlinarith only [hc,h1,h2,hXp]
  have hd : Disjoint U N := Finset.disjoint_left.mpr (fun {u} hu hn => (hU u hu).2.1 (hN u hn).1)
  have h1 : 1∉U∪N := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact False.elim (Nat.lt_irrefl _ (hU 1 h).1)
    · exact Nat.not_prime_one (hN 1 h).1
  have hsm := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (U∪N)) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hh
    · exact ⟨one_ne_zero, fun r hr hdv => (hr.not_dvd_one hdv).elim⟩
    rcases Finset.mem_union.mp hh with h | h
    · exact ⟨by have := (hU u h).1; omega, (hU u h).2.2⟩
    · exact ⟨(hN u h).1.ne_zero, fun r hr hdv => ((Nat.prime_dvd_prime_iff_eq hr (hN u h).1).mp hdv).symm ▸ h⟩)
  rw [Finset.sum_insert h1, Finset.sum_union hd, Nat.cast_one, div_one] at hsm
  change 1+((∑ u∈U, 1/(u:ℚ))+X) ≤ B at hsm
  linarith

end SparseMass

/- Bounds on the paths with a prescribed odd part of the first shift. -/

namespace SparseFibers

open SparseWeights SparseRows

private theorem quad_sum : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card=n → 4≤X →
    (∀ q∈Q, X≤q+1) →
    (∀ q∈Q, ∀ r∈Q, q<r → 4*(q+1)≤r+1) →
    ∑ q∈Q, (weight 5 q-1) ≤ 8/(3*((X:ℚ)-2)) := by
  intro n
  induction n with
  | zero =>
    intro Q X hc hx _ _
    rw [Finset.card_eq_zero.mp hc,Finset.sum_empty]
    have h : (4:ℚ)≤X := by exact_mod_cast hx
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro Q X hc hx hge hsep
    have hn : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q := Q.min' hn
    have hm : q∈Q := Finset.min'_mem _ _
    have hh := ih (Q.erase q) (4*(q+1)) (by rw [Finset.card_erase_of_mem hm,hc]; rfl) (by omega)
      (fun r hr => hsep q hm r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (Finset.min'_le Q r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm))
      (fun r hr s hs => hsep r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs))
    have hX : (4:ℚ)≤X := by exact_mod_cast hx
    have hq : (X:ℚ)≤q+1 := by exact_mod_cast hge q hm
    have hqpos : 0<(q:ℚ)-1 := by linarith
    have hf : weight 5 q-1 ≤ 2/((q:ℚ)-1) := by
      have h := weight_le_crude 5 q
      unfold crude at h
      have he : ((q:ℚ)+1)/(q-1)-1=2/(q-1) := by field_simp; ring
      linarith
    push_cast at hh
    rw [← Finset.add_sum_erase Q _ hm]
    calc
      _ ≤ 2/((q:ℚ)-1)+8/(3*(4*(q+1)-2)) := add_le_add hf hh
      _ ≤ 2/((q:ℚ)-1)+(2/3)/((q:ℚ)-1) := by
        gcongr 1
        rw [div_le_div_iff₀ (by linarith) hqpos]
        linarith
      _ = (8/3)/((q:ℚ)-1) := by ring
      _ ≤ (8/3)/((X:ℚ)-2) := by
        rw [div_le_div_iff₀ hqpos (by linarith)]
        linarith
      _ = _ := by rw [div_div]

def first (z : ℕ) := (if z%3=1 then 2 else 4)*z
private def heads (v : ℕ) : Finset ℕ := {v-1,4*v-1,16*v-1,64*v-1,256*v-1}
private def amount (z q : ℕ) := if possible q then ceil (z*path 5 q) q else 0

private theorem far {q z : ℕ} (hz : 25000≤z) (_h3 : z%3≠0) (hq : q%3=1)
    (hk : ∃ k, 1≤k ∧ q+1=2^k*z) (hne : q∉heads (first z)) :
    1024*first z ≤ q+1 := by
  obtain ⟨k,hk,he⟩ := hk
  by_cases h : 12≤k
  · have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) h)
    norm_num at hh
    dsimp [first]
    split <;> omega
  · have h' : k≤11 := by omega
    by_cases hz3 : z%3=1
    all_goals simp [heads,first,hz3] at hne ⊢
    all_goals interval_cases k <;> norm_num at he <;> omega

private theorem separation {Q : Finset ℕ} {z : ℕ} (h : ∀ q∈Q, q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*z) :
    ∀ q∈Q, ∀ r∈Q, q<r → 4*(q+1)≤r+1 := by
  intro q hq r hr hlt
  obtain ⟨hq3,k,_,he⟩ := h q hq
  obtain ⟨hr3,j,_,hj⟩ := h r hr
  by_cases h2 : k+2≤j
  · have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) h2)
    have ee : 2^(k+2)*z=4*(2^k*z) := by ring
    omega
  by_cases hjk : j≤k
  · have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) hjk)
    omega
  obtain rfl : j=k+1 := by omega
  have hh : 2^(k+1)*z=2*(2^k*z) := by ring
  omega

private theorem amount_bound {z q : ℕ} (hz : 0<z) (hq : 2≤q) (hs : possible q=true) :
    ((scale:ℚ)*z)*(weight 5 q-1) ≤ amount z q := by
  have h := weight_le_raw (q:=q) (d:=5) (k:=5) (by decide) hq
  have hnum := ceil_upper (z*path 5 q) q (by omega)
  have hnum' : (z:ℚ)*path 5 q ≤ (ceil (z*path 5 q) q:ℚ)*q := by exact_mod_cast hnum
  rw [amount, if_pos hs]
  unfold raw at h
  have hp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have hz' : (0:ℚ)<z := by exact_mod_cast hz
  have hS : (0:ℚ)<scale := by norm_num [scale]
  calc
    _ ≤ ((scale:ℚ)*z)*((path 5 q:ℚ)/(scale*q)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    _ = (z:ℚ)*(path 5 q:ℚ)/q := by field_simp
    _ ≤ _ := (div_le_iff₀ hp).mpr hnum'

private def headUnits (z v : ℕ) :=
  (([1,4,16,64,256] : List ℕ).map fun j => amount z (j*v-1)).sum

private theorem head_eval (z v : ℕ) (hv : 2≤v) :
    ∑ q∈heads v, (amount z q:ℚ) = (headUnits z v:ℚ) := by
  unfold heads headUnits
  repeat' rw [Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)]
  simp

theorem single (screen : ∀ p : ℕ, p.Prime → 25000≤p → possible p=true)
    {Q : Finset ℕ} {z : ℕ} (hz : 25000≤z) (h3 : z%3≠0)
    (hQ : ∀ q∈Q, q.Prime ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*z) :
    ((scale:ℚ)*z)*(∑ q∈Q, (weight 5 q-1)) ≤ row z := by
  let v := first z
  let H := Q ∩ heads v
  let T := Q \ H
  have hv : 50000≤v := by dsimp [v,first]; split <;> omega
  have hup : H⊆Q := Finset.inter_subset_left
  have hqlo (q) (hq : q∈Q) : 25000≤q := by
    obtain ⟨_,_,k,hk,he⟩ := hQ q hq
    have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) hk)
    norm_num at h
    omega
  have hhead : ((scale:ℚ)*z)*(∑ q∈H, (weight 5 q-1)) ≤ headUnits z v := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ q∈H, (amount z q:ℚ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hmem := hup hq
        exact amount_bound (by omega) (by have := hqlo q hmem; omega)
          (screen q (hQ q hmem).1 (hqlo q hmem))
      _ ≤ ∑ q∈heads v, (amount z q:ℚ) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
      _ = _ := head_eval _ _ (by omega)
  have htQ : T⊆Q := Finset.sdiff_subset
  have htail := quad_sum T.card T (1024*v) rfl (by omega) (fun q hq => by
    have hm := htQ hq
    have hn : q∉heads v := fun hh => (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mpr ⟨hm,hh⟩)
    exact far hz h3 (hQ q hm).2.1 (hQ q hm).2.2 hn)
    (separation (fun q hq => (hQ q (htQ hq)).2))
  have hs : (0:ℚ)<scale := by norm_num [scale]
  have hz' : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
  have hd : 0<3*(1024*v-2) := by omega
  have h1 := ceil_upper (8*z*scale) _ hd
  have h1' : (8:ℚ)*z*scale ≤ (ceil (8*z*scale) (3*(1024*v-2)):ℚ)*(3*((1024*v-2:ℕ):ℚ)) := by
    exact_mod_cast h1
  have htwo : 2≤1024*v := by omega
  push_cast [Nat.cast_sub htwo] at h1' htail
  have hd' : (0:ℚ)<3*(1024*(v:ℚ)-2) := by
    have : (50000:ℚ)≤v := by exact_mod_cast hv
    linarith
  have htail' : ((scale:ℚ)*z)*(∑ q∈T, (weight 5 q-1)) ≤ ceil (8*z*scale) (3*(1024*v-2)) := by
    calc
      _ ≤ ((scale:ℚ)*z)*(8/(3*(1024*(v:ℚ)-2))) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (8*z*(scale:ℚ))/(3*(1024*(v:ℚ)-2)) := by ring
      _ ≤ _ := (div_le_iff₀ hd').mpr h1'
  have hh := Finset.sum_sdiff (f:=fun q => weight 5 q-1) hup
  change (∑ q∈T, (weight 5 q-1)) + (∑ q∈H, (weight 5 q-1)) = _ at hh
  rw [← hh,mul_add]
  change _ ≤ ((headUnits z v + ceil (8*z*scale) (3*(1024*v-2)):ℕ):ℚ)
  push_cast
  linarith

theorem generic {Q : Finset ℕ} {z : ℕ} (hz : 25000≤z) (_h3 : z%3≠0)
    (hQ : ∀ q∈Q, q.Prime ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*z) :
    ∑ q∈Q, (weight 5 q-1) ≤ (267/200)/(z:ℚ) := by
  have hv : 50000≤first z := by dsimp [first]; split <;> omega
  have hqge : ∀ q∈Q, first z≤q+1 := by
    intro q hq
    obtain ⟨_,hq3,k,hk,he⟩ := hQ q hq
    dsimp [first]
    split
    · exact he ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hk)
    · have hkk : 2≤k := by
        by_contra hh
        obtain rfl : k=1 := by omega
        simp only [pow_one] at he
        omega
      exact he ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hkk)
  have h := quad_sum Q.card Q (first z) rfl (by omega) hqge
    (separation (fun q hq => (hQ q hq).2))
  have hl : 2*z ≤ first z := by dsimp [first]; split <;> omega
  have hh : (2:ℚ)*z ≤ first z := by exact_mod_cast hl
  have hz' : (25000:ℚ)≤z := by exact_mod_cast hz
  apply h.trans
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

end SparseFibers

/- The admissibility product bounds reciprocal mass and cardinality jointly. -/

namespace SparsePresent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

theorem cardinality_mass (N : Finset ℕ) (hz : ∀ z∈N, N.card+3≤z)
    (hadm : ∏ z∈N, (((z:ℚ)+1)/(z-2-(N.card:ℚ))) ≤ 2101/2097) :
    ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097 := by
  let v : ℕ → ℚ := fun z => ((N.card:ℚ)+3)/(z:ℚ)
  have h := one_add_sum_le_prod N v (fun z _ => by dsimp [v]; positivity)
  have hprod : ∏ z∈N, (1+v z) ≤ ∏ z∈N, (((z:ℚ)+1)/(z-2-(N.card:ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by dsimp [v]; positivity) (fun z hmem => ?_)
    have hl : (N.card:ℚ)+3 ≤ z := by exact_mod_cast hz z hmem
    have hc : (0:ℚ)≤N.card := by positivity
    have hzp : (0:ℚ)<z := by linarith
    have hd : 0<(z:ℚ)-2-N.card := by linarith
    calc
      1+v z ≤ 1+((N.card:ℚ)+3)/(z-2-N.card) := by
        dsimp [v]
        gcongr <;> linarith
      _ = _ := by field_simp; ring
  have hv : ∑ z∈N, v z = ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [v]; ring
  linarith

end SparsePresent

/- Reciprocal mass of simple and composite monomials supported on a sparse set. -/

namespace SparsePresentMass

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

theorem simple_sum {N : Finset ℕ} (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000) :
    ∑ z ∈ N, 1/(z:ℚ) ≤ 1/25000 := by
  have h := one_add_sum_le_prod N (fun z => 5/(z:ℚ)) (fun z _ => by positivity)
  have : ∑ z ∈ N, 5/(z:ℚ) = 5 * ∑ z ∈ N, 1/(z:ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem composite_sum {N U : Finset ℕ} (hN : ∀ z∈N, z.Prime ∧ 25000≤z)
    (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hU : ∀ u∈U, 1<u ∧ ¬u.Prime ∧ ∀ p, p.Prime → p∣u → p∈N) :
    ∑ u∈U, 1/(u:ℚ) ≤ 1/250000000 := by
  let X : ℚ := ∑ z∈N, 1/(z:ℚ)
  let Y : ℚ := ∑ z∈N, 1/((z:ℚ)-1)
  let B : ℚ := ∏ z∈N, (z:ℚ)/((z:ℚ)-1)
  have hX : X≤1/25000 := simple_sum hY
  have hXp : 0≤X := Finset.sum_nonneg fun i _ => by positivity
  have hr (z) (hz : z∈N) : (25000:ℚ)≤z := by exact_mod_cast (hN z hz).2
  have hYn : 0≤Y := Finset.sum_nonneg fun z hz => by
    exact div_nonneg zero_le_one (by linarith [hr z hz])
  have hYX : Y ≤ (25000/24999)*X := by
    dsimp only [Y,X]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' := hr z hz
    rw [show (25000/24999:ℚ)*(1/(z:ℚ)) = 25000/(24999*z) by ring]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hB : B ≤ 1+1/24999 := prod_recip_25000 (fun z hz => (hN z hz).2) hY
  have hprod : ∏ z∈N, (1+1/((z:ℚ)-1)) = B := by
    apply Finset.prod_congr rfl
    intro z hz
    have hne : (z:ℚ)-1≠0 := by linarith [hr z hz]
    field_simp
    ring
  have hc := one_sub_sum_mul_prod_le N (fun z : ℕ => 1/((z:ℚ)-1))
    (fun z hz => div_nonneg zero_le_one (by linarith [hr z hz]))
  rw [hprod] at hc
  change (1-Y)*B≤1 at hc
  have hB' : B≤1+(10001/10000)*X := by
    have h1 := mul_le_mul_of_nonneg_left hB hYn
    have h2 := mul_le_mul_of_nonneg_right hYX (by norm_num : (0:ℚ) ≤ 1+1/24999)
    nlinarith only [hc,h1,h2,hXp]
  have hd : Disjoint U N := Finset.disjoint_left.mpr (fun {u} hu hn => (hU u hu).2.1 (hN u hn).1)
  have h1 : 1∉U∪N := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact False.elim (Nat.lt_irrefl _ (hU 1 h).1)
    · exact Nat.not_prime_one (hN 1 h).1
  have hsm := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (U∪N)) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hh
    · exact ⟨one_ne_zero, fun r hr hdv => (hr.not_dvd_one hdv).elim⟩
    rcases Finset.mem_union.mp hh with h | h
    · exact ⟨by have := (hU u h).1; omega, (hU u h).2.2⟩
    · exact ⟨(hN u h).1.ne_zero, fun r hr hdv => ((Nat.prime_dvd_prime_iff_eq hr (hN u h).1).mp hdv).symm ▸ h⟩)
  rw [Finset.sum_insert h1, Finset.sum_union hd, Nat.cast_one, div_one] at hsm
  change 1+((∑ u∈U, 1/(u:ℚ))+X) ≤ B at hsm
  linarith

end SparsePresentMass

/- Sum the first-shift fibers and convert the resulting mass bound to a product bound. -/

namespace SparsePresentMixed

open SparseRows SparseWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

private theorem prime_fiber (surcharge : ℕ → ℕ)
    (charge : ∀ z, Nat.Prime z → 25000<z → z≤128000000 →
        (row z:ℚ)/(100000000*z) ≤ (223/200)/(z:ℚ)+11/6400000000+(surcharge z:ℚ)/1000000000000)
    {z : ℕ} {Q : Finset ℕ} (hp : z.Prime) (hl : 25000≤z) (h3 : z%3≠0)
    (hQ : ∀ q∈Q, q.Prime ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*z) :
    (∑ q∈Q, (weight 5 q-1)) ≤
      (223/200)*(1/(z:ℚ)) + (surcharge z:ℚ)*(1/1000000000000) + 11/6400000000 := by
  have hz : 25000<z := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hzq : (0:ℚ)<z := by exact_mod_cast (by omega : 0<z)
  have inv : (223/200:ℚ)/z = (223/200)*(1/(z:ℚ)) := by ring
  by_cases hi : z≤128000000
  · have mass := SparseFibers.single (fun _ hp hl => possible_prime hp hl) hl h3 hQ
    have denom : (0:ℚ)<100000000*z := by positivity
    have wh : (∑ q∈Q, (weight 5 q-1)) ≤ (row z:ℚ)/(100000000*z) := by
      apply (le_div_iff₀ denom).mpr
      simpa only [scale, Nat.cast_ofNat, mul_comm] using mass
    have payment := charge z hp hz hi
    rw [inv] at payment
    linarith
  · have big : (128000000:ℚ)≤z := by exact_mod_cast (by omega : 128000000≤z)
    have mass := SparseFibers.generic hl h3 hQ
    have overhead : (44/200:ℚ)/z ≤ (44/200)/128000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) big
    have decomp : (267/200:ℚ)/z = (223/200)*(1/(z:ℚ)) + (44/200)/z := by ring
    rw [decomp] at mass
    have nn : (0:ℚ) ≤ surcharge z := by positivity
    linarith

theorem mixed (surcharge : ℕ → ℕ)
    (charge : ∀ z, Nat.Prime z → 25000<z → z≤128000000 →
        (row z:ℚ)/(100000000*z) ≤ (223/200)/(z:ℚ)+11/6400000000+(surcharge z:ℚ)/1000000000000)
    (budget : ∀ s : Finset ℕ, ∑ z∈s, surcharge z ≤ 272803)
    (N L : Finset ℕ) (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z) (hcard : N.card ≤ 54)
    (hthin : (∏ z∈N, (1+5/(z:ℚ))) ≤ 5001/5000)
    (hadm : ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097)
    (hL : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 2∣q+1 ∧ (q+1)/2^((q+1).factorization 2)≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∏ q∈L, weight 5 q) ≤ 1/(1-(44954/1000000000:ℚ)) := by
  classical
  let donor (q : ℕ) := (q+1)/2^((q+1).factorization 2)
  let C := (L.image donor).filter (fun z => ¬z.Prime)
  let f (q : ℕ) := weight 5 q-1
  let fiber (z : ℕ) := L.filter (fun q => donor q=z)
  have shape (q : ℕ) (hq : q∈L) :
      1<donor q ∧ (∀ r, Nat.Prime r → r∣donor q → r∈N) ∧
        (1≤(q+1).factorization 2 ∧ q+1=2^((q+1).factorization 2)*donor q) := by
    have pos : donor q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : q+1≠0)).ne'
    have ne : donor q ≠ 1 := (hL q hq).2.2.2.1
    have odd : ¬ 2∣donor q := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1 ≠ 0)
    have dd : donor q ∣ q+1 := Nat.ordCompl_dvd (q+1) 2
    refine ⟨by omega, fun r hr hd => (hL q hq).2.2.2.2 r hr (fun e => odd (e ▸ hd)) (hd.trans dd), ?_, ?_⟩
    · exact Nat.prime_two.factorization_pos_of_dvd (by omega) (hL q hq).2.2.1
    · exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have composite (z : ℕ) (hz : z∈C) : 1<z ∧ ¬z.Prime ∧ ∀ r, r.Prime → r∣z → r∈N := by
    obtain ⟨him, hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
    exact ⟨(shape q hq).1,hn,(shape q hq).2.1⟩
  have disj : Disjoint N C := Finset.disjoint_left.mpr (fun z hn hc => (composite z hc).2.1 (hN z hn).1)
  have maps (q : ℕ) (hq : q∈L) : donor q∈N ∪ C := by
    by_cases hp : (donor q).Prime
    · exact Finset.mem_union_left _ ((shape q hq).2.1 _ hp (dvd_refl _))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq,hp⟩)
  have qshape (z) : ∀ q∈fiber z, q.Prime ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*z := by
    intro q hx
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hx
    exact ⟨(hL q hq).1,(hL q hq).2.1,_,(shape q hq).2.2.1,he ▸ (shape q hq).2.2.2⟩
  have fiberMass : (∑ q∈L, f q) = (∑ z∈N, ∑ q∈fiber z, f q) + ∑ z∈C, ∑ q∈fiber z, f q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g:=donor) (t:=N∪C) maps, Finset.sum_union disj]
  have nMass : (∑ z∈N, ∑ q∈fiber z, f q) ≤
      (223/200)*(∑ z∈N, 1/(z:ℚ)) + (∑ z∈N, (surcharge z:ℚ))*(1/1000000000000)
        + (N.card:ℚ)*(11/6400000000) := by
    calc
      _ ≤ ∑ z∈N, ((223/200)*(1/(z:ℚ)) + (surcharge z:ℚ)*(1/1000000000000) + 11/6400000000) := by
        refine Finset.sum_le_sum fun z hz => prime_fiber surcharge charge (hN z hz).1 (hN z hz).2 ?_ (qshape z)
        intro hz3
        have hh : 3∣z := Nat.dvd_of_mod_eq_zero hz3
        have eq := (Nat.dvd_prime (hN z hz).1).mp hh
        have large := (hN z hz).2
        omega
      _ = _ := by
        simp only [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have cMass : (∑ z∈C, ∑ q∈fiber z, f q) ≤ (267/200)*(∑ z∈C, 1/(z:ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hgt,_,hsmooth⟩ := composite z hz
    have hf := hsmooth z.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd z)
    have ge := (hN _ hf).2.trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd z))
    have h3 : z%3≠0 := fun e => by
      have bad := (hN 3 (hsmooth 3 (by decide) (Nat.dvd_of_mod_eq_zero e))).2
      omega
    simpa only [div_eq_mul_inv, one_mul] using SparseFibers.generic ge h3 (qshape z)
  have nsum := SparseMass.simple_sum hthin
  have csum := SparsePresentMass.composite_sum hN hthin composite
  have ds : ∑ z∈N, (surcharge z:ℚ) ≤ 272803 := by exact_mod_cast budget N
  have nc : (N.card:ℚ) ≤ 54 := by exact_mod_cast hcard
  have total : (∑ q∈L, f q) ≤ 44954/1000000000 := by
    by_cases hc : N.card≤44
    · have hcn : (N.card:ℚ)≤44 := by exact_mod_cast hc
      linarith only [fiberMass,nMass,cMass,nsum,csum,ds,hcn]
    · have hcn : (45:ℚ)≤N.card := by exact_mod_cast (show 45≤N.card by omega)
      have hx : (0:ℚ)≤ ∑ z∈N, 1/(z:ℚ) := Finset.sum_nonneg fun _ _ => by positivity
      have had : 48*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097 :=
        (mul_le_mul_of_nonneg_right (by linarith only [hcn] : (48:ℚ)≤N.card+3) hx).trans hadm
      linarith only [fiberMass,nMass,cMass,had,csum,ds,nc]
  have nn (q : ℕ) (hq : q∈L) : 0≤f q := by
    have pr := (hL q hq).1
    have lower := (base 5 q pr.two_le).1
    have inv : (0:ℚ) ≤ 1/q := by positivity
    change 0 ≤ weight 5 q-1
    linarith
  have raw := one_sub_sum_mul_prod_le L f nn
  have factor (q : ℕ) : 1+f q = weight 5 q := by dsimp [f]; ring
  simp only [factor] at raw
  have nonneg : 0 ≤ ∏ q∈L, weight 5 q := Finset.prod_nonneg fun q hq => by
    have hf := nn q hq
    change 0 ≤ weight 5 q-1 at hf
    linarith
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<1-44954/1000000000)).mpr
  calc
    _ ≤ (∏ q∈L, weight 5 q) * (1 - ∑ q∈L, f q) :=
       mul_le_mul_of_nonneg_left (by linarith only [total]) nonneg
    _ ≤ 1 := by simpa only [mul_comm (1 - ∑ q∈L, f q)] using raw

end SparsePresentMixed

/- Weighted mixed roots in the #43304 sparse kernel. The path-master proof is adapted from Erdos1052C18.masterU_48, the fixed paths and numerical threshold proofs from @mattdorman's #43304, and the cardinality argument from @jaredwilder's #48188. -/
namespace SparseActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3 hiding H1 H2 main
open scoped BigOperators

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma prod_affine_ge {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℚ)
    (c : ℚ) (hc : 1 ≤ c) (hx : ∀ z ∈ S, 0 ≤ x z) :
    1 + c * ((∏ z ∈ S, (1 + x z)) - 1) ≤ ∏ z ∈ S, (1 + c*x z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have hP : 1 ≤ ∏ z ∈ s, (1 + x z) :=
      Finset.one_le_prod fun z hz => by linarith [hxs z hz]
    have hnon : 0 ≤ 1 + c*x a := by nlinarith
    have hih := mul_le_mul_of_nonneg_left (ih hxs) hnon
    have hcross : 0 ≤ c*x a*(c-1)*((∏ z ∈ s, (1+x z))-1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hxa) (by linarith)) (by linarith)
    nlinarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma cardinality_band (S : Finset ℕ)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hA : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    S.card ≤ 54 := by
  by_contra! hc
  let c : ℚ := ((S.card:ℚ)+3)/5
  have hcard : (55:ℚ) ≤ S.card := by exact_mod_cast hc
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hp := prod_affine_ge S (fun z => 5/(z:ℚ)) c hc1 (fun z hz => by positivity)
  have hcmp : (∏ z ∈ S, (1+c*(5/(z:ℚ)))) ≤ ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · exact add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))
    · have hz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hmin z hz
      have hden : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith
      have hz0 : 0 < (z:ℚ) := by linarith
      dsimp [c]
      have he : (1:ℚ) + ((S.card:ℚ)+3)/5*(5/(z:ℚ)) = 1+((S.card:ℚ)+3)/(z:ℚ) := by field_simp
      rw [he, le_div_iff₀ hden]
      have haux : (((S.card:ℚ)+3)/(z:ℚ))*z = (S.card:ℚ)+3 := div_mul_cancel₀ _ hz0.ne'
      have hq : 0 ≤ ((S.card:ℚ)+3)/(z:ℚ) := by positivity
      have hk : 0 ≤ (S.card:ℚ)+2 := by positivity
      nlinarith [mul_nonneg hq hk]
  have hb := hp.trans (hcmp.trans hA)
  have hl : 0 < c * ((∏ z ∈ S, (1+5/(z:ℚ))) - 6001/6000) :=
    mul_pos (by linarith) (by linarith)
  dsimp [c] at hb hl
  nlinarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma mixed_regular {q : ℕ} (hm : (q+1)/2^((q+1).factorization 2) ≠ 1)
    (hlarge : ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → 25000≤r) :
    q ∉ ({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ) := by
  intro hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hm (Nat.ordCompl_self_pow (k := 2) Nat.prime_two)
  · exact (by decide : ¬ 25000 ≤ 3) (hlarge 3 (by norm_num) (by decide) (by decide))
  · exact (by decide : ¬ 25000 ≤ 5) (hlarge 5 (by norm_num) (by decide) (by decide))
  · exact (by decide : ¬ 25000 ≤ 19) (hlarge 19 (by norm_num) (by decide) (by decide))
  · exact hm (Nat.ordCompl_self_pow (k := 3) Nat.prime_two)
  · exact (by decide : ¬ 25000 ≤ 7) (hlarge 7 (by norm_num) (by decide) (by decide))
  · exact hm (Nat.ordCompl_self_pow (k := 5) Nat.prime_two)
  · exact (by decide : ¬ 25000 ≤ 31) (hlarge 31 (by norm_num) (by decide) (by decide))
  · exact (by decide : ¬ 25000 ≤ 3967) (hlarge 3967 (by norm_num) (by decide) (by decide))
  · exact (by decide : ¬ 25000 ≤ 7933) (hlarge 7933 (by norm_num) (by decide) (by decide))
  · exact hm (Nat.ordCompl_self_pow (k := 7) Nat.prime_two)
  · exact hm (Nat.ordCompl_self_pow (k := 13) Nat.prime_two)
  · exact hm (Nat.ordCompl_self_pow (k := 17) Nat.prime_two)
  · exact hm (Nat.ordCompl_self_pow (k := 19) Nat.prime_two)


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma successor_regular {p c : ℕ} (hc : c.Prime) (hlarge : 20699 ≤ c) (hdiv : c ∣ p+1) :
    p ∉ ({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ) := by
  intro h
  have hle := Nat.le_of_dvd (by omega : 0 < p+1) hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  · have hd : c ∣ 8*7933 := hdiv
    rcases hc.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd (by decide : 0<8) h; omega
    · have := Nat.le_of_dvd (by decide : 0<7933) h; omega
  · have hd : c ∣ 2^17 := hdiv
    have := Nat.le_of_dvd (by decide : 0<2) (hc.dvd_of_dvd_pow hd); omega
  · have hd : c ∣ 2^19 := hdiv
    have := Nat.le_of_dvd (by decide : 0<2) (hc.dvd_of_dvd_pow hd); omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma small_cofactor (m : ℕ) (h : m%3=2) (hr : ∀ r : ℕ, r.Prime → r≠2 → r∣m → 128 ≤ r) :
    m = 2 ∨ m = 8 ∨ m = 32 ∨ 128 ≤ m := by
  by_cases hle : m < 128
  · have hmpos : 0 < m := by omega
    have hunit : (m / 2 ^ m.factorization 2) = 1 := by
      by_contra hne
      obtain ⟨r,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hne
      have hd' := hd.trans (Nat.ordCompl_dvd m 2)
      have hr2 : r ≠ 2 := fun he => Nat.not_dvd_ordCompl Nat.prime_two hmpos.ne' (he ▸ hd)
      have := hr r hp hr2 hd'; have := Nat.le_of_dvd hmpos hd'; omega
    have he := Nat.ordProj_mul_ordCompl_eq_self m 2
    rw [hunit, mul_one] at he
    change 2 ^ m.factorization 2 = m at he
    generalize m.factorization 2 = k at he
    have hk : k < 7 := by
      by_contra! h7
      have hb : (2 : ℕ)^7 ≤ 2^k := Nat.pow_le_pow_right (by decide) h7
      omega
    interval_cases k <;> norm_num at he <;> omega
  · omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem masterWeighted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hMixed : ∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ q%3=1 ∧ 2∣q+1 ∧
      (q+1)/2^((q+1).factorization 2)≠1 ∧ ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N) →
      (∏ q ∈ L, β q) ≤ 1/(1-D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    apply hMixed
    intro q hq
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨hLP q hqL, by omega, h2, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  linarith

end SparseActual

namespace PresentHeads
open SparseWeights SparseRows

def strip : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m => if 2 ∣ m then strip d (m / 2) else m

theorem strip_dvd (d m : ℕ) : strip d m ∣ m := by
  induction d generalizing m with
  | zero => exact dvd_rfl
  | succ d ih =>
    simp only [strip]
    split
    · exact (ih _).trans (Nat.div_dvd_of_dvd ‹2 ∣ m›)
    · exact dvd_rfl

def allowed (q m : ℕ) : Bool :=
  let t := strip 16 m
  if t ≤ 2 then true else
  let r := t.minFac
  r == 2 || 20699 ≤ r || (r == 607 && q < 607)

theorem allowed_sound {q m : ℕ}
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ q<607)) :
    allowed q m = true := by
  unfold allowed
  dsimp only
  split
  · rfl
  next ht =>
    let t := strip 16 m
    have htp : t ≠ 1 := by change strip 16 m ≠ 1; omega
    by_cases e : t.minFac = 2
    · change ((t.minFac == 2) || _ || _) = true
      simp [e]
    rcases hs t.minFac (Nat.minFac_prime htp) e ((Nat.minFac_dvd t).trans (strip_dvd _ _)) with h|⟨h,h'⟩
    · change (_ || decide (20699 ≤ t.minFac) || _) = true
      simp [h]
    · change (_ || _ || (t.minFac == 607 && decide (q < 607))) = true
      simp [h,h']

def test (q lo b i : ℕ) : Bool :=
  let m := 6*i+2
  let p := m*q-1
  p < lo || 2*10^12 ≤ b*(p-1) || !(allowed q m) || !(possible p) ||
    path 5 p * 10^12 ≤ b * scale * p

def check (q lo b : ℕ) : ℕ → ℕ → Bool
  | 0, i => test q lo b i
  | d+1, i => check q lo b d i && check q lo b d (i+2^d)

theorem check_spec (q lo b d i : ℕ) (h : check q lo b d i = true)
    {j : ℕ} (hj : i ≤ j) (hji : j < i+2^d) : test q lo b j = true := by
  induction d generalizing i with
  | zero =>
    have e : j=i := by norm_num at hji; omega
    simpa [e,check] using h
  | succ d ih =>
    change (_ && _) = true at h
    rw [Bool.and_eq_true] at h
    rw [pow_succ] at hji
    by_cases h' : j < i+2^d
    · exact ih i h.1 hj h'
    · exact ih (i+2^d) h.2 (by omega) (by omega)

theorem crude_of_bound {q b : ℕ} (hq : 2≤q) (h : 2*10^12 ≤ b*(q-1)) :
    weight 5 q ≤ 1+(b:ℚ)/10^12 := by
  apply (weight_le_crude _ _).trans
  have hc : (2:ℚ)*10^12 ≤ b*((q:ℚ)-1) := by
    have h' : (2:ℚ)*10^12 ≤ b*((q-1:ℕ):ℚ) := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1≤q), Nat.cast_one] at h'
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  unfold crude
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem raw_of_bound {q b : ℕ} (hq : 2≤q) (h : path 5 q * 10^12 ≤ b * scale * q) :
    weight 5 q ≤ 1+(b:ℚ)/10^12 := by
  apply (weight_le_raw (k:=5) (by rfl) hq).trans
  unfold raw
  gcongr 1
  have hp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have hs : (0:ℚ)<scale := by norm_num [scale]
  rw [div_le_div_iff₀ (mul_pos hs hp) (by norm_num)]
  exact_mod_cast (show path 5 q * 10^12 ≤ b * (scale * q) by simpa [Nat.mul_assoc] using h)

theorem covers {q lo b d : ℕ} (hcheck : check q lo b d 0 = true)
    (hcut : 2*10^12 ≤ b*((6*(2^d)+2)*q-2))
    {m p : ℕ} (hpp : p.Prime) (hp : 25000 ≤ p) (hlo : lo ≤ p)
    (he : p+1=m*q) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ q<607)) :
    weight 5 p ≤ 1+(b:ℚ)/10^12 := by
  let j := m/6
  have ej : 6*j+2=m := by dsimp only [j]; omega
  by_cases hin : j < 2^d
  · have ht := check_spec q lo b d 0 hcheck (j:=j) (by omega) (by omega)
    have hallow := allowed_sound hs
    have hposs := possible_prime hpp hp
    have eqp : m*q-1=p := by omega
    simp only [test, ej, eqp, hallow, hposs, Bool.not_true, Bool.or_false,
      decide_eq_true_eq, Bool.or_eq_true] at ht
    rcases ht with ((h|h)|h)
    · omega
    · exact crude_of_bound (by omega) h
    · exact raw_of_bound (by omega) h
  · apply crude_of_bound (by omega)
    apply hcut.trans (Nat.mul_le_mul_left b _)
    have hm' : 6*2^d+2 ≤ m := by omega
    have hh := Nat.mul_le_mul_right q hm'
    omega

theorem cofactor_small {q p m : ℕ} (he : p+1=m*q) (hq : 223 ≤ q)
    (hsq : ¬ q*q ∣ p+1)
    (hmin : ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r<20699 → q≤r)
    (hgap : ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r<20699 → r=223 ∨ r=607) :
    ∀ r : ℕ, r.Prime → r≠2 → r∣m → 20699≤r ∨ (r=607 ∧ q<607) := by
  intro r hr hr2 hrd
  by_cases h : 20699 ≤ r
  · exact Or.inl h
  have hd : r∣p+1 := he ▸ dvd_mul_of_dvd_left hrd _
  have hle := hmin r hr hr2 hd (by omega)
  have hne : r≠q := by
    rintro rfl
    exact hsq (he ▸ Nat.mul_dvd_mul hrd (dvd_refl _))
  rcases hgap r hr hr2 hd (by omega) with h|h <;> omega

theorem cofactor_mod {q p m : ℕ} (he : p+1=m*q) (hp : p%6=1) (hq : q%6=1) : m%6=2 := by
  have h := congrArg (fun z : ℕ => z%6) he
  simpa only [Nat.add_mod p, hp, Nat.mul_mod m q, hq, Nat.mul_one, Nat.mod_mod] using h.symm



set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head223 {m p : ℕ} (hpp : p.Prime) (hlo : 6220361 ≤ p)
    (he : p+1=m*223) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 223<607)) :
    weight 5 p ≤ 1+(160204:ℚ)/10^12 := by
  exact covers (q:=223) (lo:=6220361) (b:=160204) (d:=14) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head607 {m p : ℕ} (hpp : p.Prime) (hlo : 16931657 ≤ p)
    (he : p+1=m*607) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 607<607)) :
    weight 5 p ≤ 1+(57563:ℚ)/10^12 := by
  exact covers (q:=607) (lo:=16931657) (b:=57563) (d:=14) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head63463 {m p : ℕ} (hpp : p.Prime) (hlo : 1770236921 ≤ p)
    (he : p+1=m*63463) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 63463<607)) :
    weight 5 p ≤ 1+(562:ℚ)/10^12 := by
  exact covers (q:=63463) (lo:=1770236921) (b:=562) (d:=14) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head131071 {m p : ℕ} (hpp : p.Prime) (hlo : 4194271 ≤ p)
    (he : p+1=m*131071) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 131071<607)) :
    weight 5 p ≤ 1+(269169:ℚ)/10^12 := by
  exact covers (q:=131071) (lo:=4194271) (b:=269169) (d:=4) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head524287 {m p : ℕ} (hpp : p.Prime) (hlo : 16777183 ≤ p)
    (he : p+1=m*524287) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 524287<607)) :
    weight 5 p ≤ 1+(60537:ℚ)/10^12 := by
  exact covers (q:=524287) (lo:=16777183) (b:=60537) (d:=4) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem head1048573 {m p : ℕ} (hpp : p.Prime) (hlo : 2147477503 ≤ p)
    (he : p+1=m*1048573) (hm : m%6=2)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → 20699 ≤ r ∨ (r=607 ∧ 1048573<607)) :
    weight 5 p ≤ 1+(473:ℚ)/10^12 := by
  exact covers (q:=1048573) (lo:=2147477503) (b:=473) (d:=10) (by decide +kernel) (by decide +kernel)
    hpp (by omega) hlo he hm hs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem beta104_le_weight :
    ((1048574:ℚ)/1048573)*(1+(473:ℚ)/10^12) ≤ weight 5 1048573 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 90000 in
theorem alternate524_le_beta104 :
    1+(60537:ℚ)/10^12 ≤ ((1048574:ℚ)/1048573)*(1+(473:ℚ)/10^12) := by norm_num

end PresentHeads

namespace PresentHeads

theorem six_of_three {p : ℕ} (hp : p.Prime) (hm : p%3=1) : p%6=1 := by
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem no_odd_divisor_524 {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) :
    ¬ r ∣ 524287+1 := by
  intro hd
  have hp : r ∣ 2^19 := by simpa only [show (524287+1:ℕ)=2^19 by decide] using hd
  have h := hr.dvd_of_dvd_pow hp
  exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)

theorem only_odd_divisor_104 {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (hd : r ∣ 1048573+1) : r=524287 := by
  have hp : r ∣ 2*524287 := by simpa only [show (1048573+1:ℕ)=2*524287 by decide] using hd
  rcases hr.dvd_mul.mp hp with h|h
  · exact (h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).elim
  · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h

end PresentHeads

/- Weighted mixed roots in the #43304 sparse kernel. The path-master proof is adapted from Erdos1052C18.masterU_48, the fixed paths and numerical threshold proofs from @mattdorman's #43304, and the cardinality argument from @jaredwilder's #48188. -/
namespace SparseActualPresent
open SparseActual SparseWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3 hiding H1 H2 main
open scoped BigOperators

set_option maxRecDepth 4000 in
set_option maxHeartbeats 140000 in
lemma transferMod {p m c : ℕ} (hm : p%3=1) (hcmod : c%3=1) (he' : p+1=m*c) : m%3=2 := by
  have h := congrArg (· % 3) he'
  change (p+1)%3=(m*c)%3 at h
  rw [Nat.add_mod, Nat.mul_mod, hm, hcmod] at h
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 140000 in
lemma large_of_regular {p : ℕ} (h2 : p≠2)
    (hgap : p<20699 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=7933)
    (hr : p∉({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ)) : 20699 ≤ p := by
  by_contra! hlt
  rcases hgap hlt with h|h|h|h|h|h|h|h|h|h
  · exact h2 h
  all_goals subst p; exact hr (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 140000 in
theorem fixedPaths {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hMix : ∀ N L : Finset ℕ, (∀ z ∈ N, z.Prime ∧ 25000 ≤ z) → N.card ≤ 54 →
      (∏ z ∈ N, (1+5/(z:ℚ))) ≤ 5001/5000 →
      ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097 →
      (∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 2∣q+1 ∧ (q+1)/2^((q+1).factorization 2)≠1 ∧
        ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N) →
      (∏ q ∈ L, weight 5 q) ≤ 1/(1-(44954/1000000000:ℚ)))
    (hcard : N.card ≤ 54) (hthin : (∏ z ∈ N, (1+5/(z:ℚ))) ≤ 5001/5000)
    (hgap : ∀ q ∈ P, q < 20699 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933)
    (hAdm : ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h127 : 127 ∉ P)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h8191 : 8191 ∉ P) (h19423 : 19423 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h7933N : 7933 ∉ N := fun h => by have := hN25 7933 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 7933 h7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) h7933N p hp 63463 h63463 hd (by norm_num)
  have gap := gap9 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h7933
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 7933 ∨ 13947 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e7933 : r = 7933; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7933))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e7933)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1 + 57563 / 10^12)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1 + 57563 / 10^12))) else
      if p = 19 then 20 / 19 * (608 / 607 * (1 + 57563 / 10^12)) else
      if p = 607 then 608 / 607 * (1 + 57563 / 10^12) else
      if p = 7 then 8 / 7 * (224 / 223 * (1 + 160204 / 10^12)) else
      if p = 223 then 224 / 223 * (1 + 160204 / 10^12) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12)))) else
      if p = 3967 then 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12))) else
      if p = 7933 then 7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12)) else
      if p = 63463 then 63464 / 63463 * (1 + 562 / 10^12) else
      if p = 127 then 1 else
      if p = 8191 then 1 else
      if p = 131071 then 131072 / 131071 * (1 + 269169 / 10^12) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (1 + 473 / 10^12)) else
      if p = 1048573 then 1048574 / 1048573 * (1 + 473 / 10^12) else weight 5 p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1 + 57563 / 10^12)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1 + 57563 / 10^12))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1 + 57563 / 10^12)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1 + 57563 / 10^12) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1 + 160204 / 10^12)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1 + 160204 / 10^12) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12)))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12))) := by rw [hβ]; norm_num
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63463 * (1 + 562 / 10^12)) := by rw [hβ]; norm_num
  have b63463 : β 63463 = 63464 / 63463 * (1 + 562 / 10^12) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (1 + 269169 / 10^12) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (1 + 473 / 10^12)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (1 + 473 / 10^12) := by rw [hβ]; norm_num
  have bd (p : ℕ) (hp : p∉({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ)) (hne : p≠1048573) : β p=weight 5 p := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp only [hβ, if_neg hp.1, if_neg hp.2.1, if_neg hp.2.2.1, if_neg hp.2.2.2.1, if_neg hp.2.2.2.2.1,
      if_neg hp.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.2.1,
      if_neg hp.2.2.2.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.2.2.2.2.1,
      if_neg hp.2.2.2.2.2.2.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.2.2.2.2.2.2.1, if_neg hp.2.2.2.2.2.2.2.2.2.2.2.2.2, if_neg hne]
  have hmod (p : ℕ) (hp : p ∈ P) (hge : 20699 ≤ p) : p%3=1 := by
    have h3 : ¬ 3 ∣ p+1 := fun h => by have := T3 p hp h; omega
    have hp3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp h
      omega
    omega
  have head_inputs (c p : ℕ) (hc : c∈P) (hp : p∈P) (hlarge : 1048573 < p)
      (hcmin : 223≤c) (hc6 : c%6=1) (hd : c∣p+1)
      (hmin : ∀ r : ℕ, r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) :
      ∃ k : ℕ, p+1=k*c ∧ k%6=2 ∧
        ∀ r : ℕ, r.Prime → r≠2 → r∣k → 20699≤r ∨ (r=607 ∧ c<607) := by
    obtain ⟨k,hk⟩ := hd
    have he : p+1=k*c := by simpa only [Nat.mul_comm c] using hk
    refine ⟨k,he, PresentHeads.cofactor_mod he (PresentHeads.six_of_three (hP p hp).1
      (hmod p hp (by omega))) hc6, PresentHeads.cofactor_small he hcmin
      (S4b c (hP c hc).1 (hP c hc).2 (hPN c hc) p hp) ?_ ?_⟩
    · intro r hr hr2 hrd hlt
      exact hmin r hr hr2 (fun hx => by have := hN25 r hx; omega) hrd
    · intro r hr hr2 hrd hlt
      have hrP := S1 r hr hr2 (fun hx => by have := hN25 r hx; omega) p hp hrd
      rcases hgap r hrP hlt with e|e|e|e|e|e|e|e|e|e <;> subst r
      · contradiction
      · have := T3 p hp hrd; omega
      · have := T5 p hp hrd; omega
      · have := T7 p hp hrd; omega
      · have := T19 p hp hrd; omega
      · have := T31 p hp hrd; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := T3967 p hp hrd; omega
      · have := T7933 p hp hrd; omega
  have bdlarge (p : ℕ) (hp : 1048573 < p) : β p=weight 5 p := by
    apply bd p _ (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e7933 : p = 7933; · subst e7933; rw [b7933]; norm_num
    by_cases e63463 : p = 63463; · subst e63463; rw [b63463]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; exact absurd hp h8191
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst p; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst p; rw [b1048573]; norm_num
    have hreg : p∉({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ) := by
      simp [e3, e5, e7, e19, e31, e223, e607, e3967, e7933, e63463, e127, e8191, e131, e524]
    have hge : 20699 ≤ p := large_of_regular (hP p hp).2 (hgap p hp) hreg
    rw [bd p hreg e104]; exact SparseWeights.base 5 p (by omega)
  refine masterWeighted hP hN hK hKr hNb (44954/1000000000) (by norm_num) E hm T3 β ?_ hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro L hL
    have hg := hMix N L (fun z hz => ⟨(hN z hz).1,hN25 z hz⟩) hcard hthin hAdm
      (fun q hq => ⟨(hP q (hL q hq).1).1, (hL q hq).2⟩)
    refine (Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)).trans hg
    · have h := (hB q (hL q hq).1).1
      have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      linarith
    · by_cases e : q=1048573
      · subst q; rw [b1048573]; exact PresentHeads.beta104_le_weight
      · exact (bd q (mixed_regular (hL q hq).2.2.2.1
          (fun r hr hr2 hd => hN25 r ((hL q hq).2.2.2.2 r hr hr2 hd))) e).le
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16931657 ≤ p := T607_13947 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            by_cases e7933 : r = 7933
            · subst e7933; obtain rfl := T7933 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      obtain ⟨j,he,hm,hs⟩ := head_inputs 607 p hc hp (by omega) (by decide) (by decide) hd hmin
      have hhead := PresentHeads.head607 (hP p hp).1 hge he hm hs
      rw [b607, bdlarge p (by omega)]
      have hcoef : 1+1/((607:ℕ):ℚ) = (608:ℚ)/607 := by norm_num
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hhead (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 6220361 ≤ p := T223_13947 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      obtain ⟨j,he,hm,hs⟩ := head_inputs 223 p hc hp (by omega) (by decide) (by decide) hd hmin
      have hhead := PresentHeads.head223 (hP p hp).1 hge he hm hs
      rw [b223, bdlarge p (by omega)]
      have hcoef : 1+1/((223:ℕ):ℚ) = (224:ℚ)/223 := by norm_num
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hhead (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 7933 := T3967 p hp hd; rw [b3967, b7933]; norm_num
    by_cases e7933 : c = 7933; · subst e7933; obtain rfl : p = 63463 := T7933 p hp hd; rw [b7933, b63463]; norm_num
    by_cases e63463 : c = 63463
    · subst e63463
      have hge : 1770236921 ≤ p := T63463_13947 (hP p hp).1 hd
        (S4b 63463 (hP 63463 hc).1 (by norm_num) (hPN 63463 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      obtain ⟨j,he,hm,hs⟩ := head_inputs 63463 p hc hp (by omega) (by decide) (by decide) hd hmin
      have hhead := PresentHeads.head63463 (hP p hp).1 hge he hm hs
      rw [b63463, bdlarge p (by omega)]
      have hcoef : 1+1/((63463:ℕ):ℚ) = (63464:ℚ)/63463 := by norm_num
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hhead (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; exact absurd hc h8191
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13947 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      obtain ⟨j,he,hm,hs⟩ := head_inputs 131071 p hc hp (by omega) (by decide) (by decide) hd hmin
      have hhead := PresentHeads.head131071 (hP p hp).1 hge he hm hs
      rw [b131071, bdlarge p (by omega)]
      have hcoef : 1+1/((131071:ℕ):ℚ) = (131072:ℚ)/131071 := by norm_num
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hhead (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      by_cases hp104 : p = 1048573
      · subst hp104; rw [b524287, b1048573]; norm_num
      · have hge : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
          (S4b 524287 (hP 524287 hc).1 (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega)
          hp104
        obtain ⟨j,he,hm,hs⟩ := head_inputs 524287 p hc hp (by omega) (by decide) (by decide) hd hmin
        have hhead := PresentHeads.head524287 (hP p hp).1 hge he hm hs
        rw [b524287, bdlarge p (by omega)]
        have hcoef : 1+1/((524287:ℕ):ℚ) = (524288:ℚ)/524287 := by norm_num
        rw [hcoef]
        exact mul_le_mul_of_nonneg_left (hhead.trans PresentHeads.alternate524_le_beta104) (by norm_num)
    by_cases e104 : c = 1048573
    · subst e104
      have hge : 2147477503 ≤ p := T1048573_13947 (hP p hp).1 hd
        (S4b 1048573 (hP 1048573 hc).1 (by norm_num) (hPN 1048573 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      obtain ⟨j,he,hm,hs⟩ := head_inputs 1048573 p hc hp (by omega) (by decide) (by decide) hd hmin
      have hhead := PresentHeads.head1048573 (hP p hp).1 hge he hm hs
      rw [b1048573, bdlarge p (by omega)]
      have hcoef : 1+1/((1048573:ℕ):ℚ) = (1048574:ℚ)/1048573 := by norm_num
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hhead (by norm_num)
    have hreg : c∉({3,5,19,607,7,223,31,3967,7933,63463,127,8191,131071,524287}:Finset ℕ) := by
      simp [e3, e5, e7, e19, e31, e223, e607, e3967, e7933, e63463, e127, e8191, e131, e524]
    have hge : 20699 ≤ c := large_of_regular (hP c hc).2 (hgap c hc) hreg
    have h2c := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    have hm := hmod p hp (by omega)
    have hcmod := hmod c hc hge
    obtain ⟨m, he⟩ := hd
    have he' : p+1=m*c := by simpa [mul_comm] using he
    have hm3 := transferMod hm hcmod he'
    have hlarge (r : ℕ) (hr : r.Prime) (hr2 : r≠2) (hrm : r∣m) : 128 ≤ r := by
      by_contra! hlt
      have hrd : r ∣ p+1 := he' ▸ dvd_mul_of_dvd_left hrm c
      have hrN : r∉N := fun hz => by have := hN25 r hz; omega
      have := hmin r hr hr2 hrN hrd
      omega
    have hp104 : p≠1048573 := by
      rintro rfl
      exact e524 (PresentHeads.only_odd_divisor_104 (hP c hc).1 (hP c hc).2 ⟨m,he⟩)
    rw [bd c hreg e104, bd p (successor_regular (hP c hc).1 hge ⟨m,he⟩) hp104]
    exact SparseWeights.step (fun _ hpp hl => SparseRows.possible_prime hpp hl)
      5 c p m hge (hP p hp).1 he' (small_cofactor m hm3 hlarge)
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

set_option maxRecDepth 4000 in
set_option maxHeartbeats 140000 in
theorem public_of_bounds
    (hMix : ∀ N L : Finset ℕ, (∀ z ∈ N, z.Prime ∧ 25000 ≤ z) → N.card ≤ 54 →
      (∏ z ∈ N, (1+5/(z:ℚ))) ≤ 5001/5000 →
      ((N.card:ℚ)+3)*(∑ z∈N, 1/(z:ℚ)) ≤ 4/2097 →
      (∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 2∣q+1 ∧ (q+1)/2^((q+1).factorization 2)≠1 ∧
        ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N) →
      (∏ q ∈ L, weight 5 q) ≤ 1/(1-(44954/1000000000:ℚ))) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64 hband hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 _h524 hgap2
  exfalso
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩
  have m131071 : 131071 ∈ P := (hmem 131071).mpr ⟨prime_131071, by norm_num, h131, fun hx =>
    h131n ((hS 131071).mp hx).2.2⟩
  have hcard := cardinality_band S (fun z hz => (hadm1 z hz).2) hband hadm2
  have hgap : ∀ q ∈ P, q < 20699 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 :=
    fun q hq hlt => hgap2 q (hP q hq).1 ((hmem q).mp hq).2.2.1 hlt
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have h127 : 127 ∉ P := fun hx => by
    rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have hadm := SparsePresent.cardinality_mass S (fun z hz => (hadm1 z hz).2) hadm2
  exact fixedPaths hP hPN hNS hK hKr hKK1 hNb hge hMix hcard hthin hgap hadm E
    ((by decide : 48 ≤ 64).trans hm64) T3 T5 h127 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423

end SparseActualPresent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 :=
  SparseActualPresent.public_of_bounds
    (SparsePresentMixed.mixed SparsePresentRows.surcharge
      (fun _ hz lo hi => SparsePresentRows.charge hz lo hi) SparsePresentRows.surcharge_sum)
