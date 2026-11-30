import Mathlib

/-! Four prime witnesses between every pair of consecutive positive cubes up to
1000³ and 1001³. Witness offsets and a common multiple serve as hints.
All divisibility, primality, ordering, and interval tests are kernel checked.
The range-checking combinators follow the repository proof of
OeisA233549.conjecture_2.R1.H1. -/

namespace CubePrimeCounts.Finite
private def checkRange (test : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | len+1 => test (a+len) && checkRange test a len

private theorem checkRange_sound {test : ℕ → Bool} {a len i : ℕ}
    (h : checkRange test a len = true) (lo : a ≤ i) (hi : i < a+len) :
    test i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain ⟨last, prev⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = a+len
    · exact eq ▸ last
    · exact ih prev (by omega)

private def Band (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → f i = true
private theorem combine {f : ℕ → Bool} {a b c : ℕ} (l : Band f a b) (r : Band f b c) :
    Band f a c := by
  intro i lo hi
  by_cases sep : i < b
  · exact l i lo sep
  · exact r i (by omega) hi
private theorem bandOf {f : ℕ → Bool} {a len : ℕ} (h : checkRange f a len = true) :
    Band f a (a+len) := fun _ lo hi => checkRange_sound h lo hi


private def commonMultiple : ℕ := 0x72849be445cbed5c355bc3e7eada94dbb991242e3157b85b01fec58df21dd175e9892f94ec153ec358d94a8684b7d12b9a6256bc5dc9e94106d23536386d90a97f619464c9e903615a344c284a135cc1bfc2859995683a62c385d52d8553cd6710b609bf728d50dee1d4746d59ee8b5b6c75b0c44dd2fd20425fa89dc9a2c72ccfdb0762fc2cf49b4f62a152907e13d3b8cf687514edd10a1dc6160ecbd5ab1a5034c809e52eb38a8bc85d90bddcb5ea36d0aba1d6de95cd0366b808b399056a5cbcfe571365bad3099412fef1f6a2da8fb56b429889c3d7a0f4349c41c4d24a2ab1003da5ed5a9392721fd342fb7d2559ea4bb44890c504a9a6d1c3300777e80656dd50e9a95f1b04dd708b2d191ccebc293631e2d3c896067a68b3ac43a43f6e0f0993745330ccc5421e719a9373cd9631b077f286e1f73e5ee8195130f48ea9e051fc4eb5e78ead58065ec0f32ffded00a6ae20477b726fc56eddcae87718d653d2a502cf7c5e4a6d30957a827d4ef6512a60fb44320e03c5df3901b1cbd997e0ff15cb339e26268f71db0b2876ec05ead055ee4a39ba5033ab03da9252f03be1406a935dcf3c6cba45c793ee0f28d29ee6de002e8dedeb09ccc0d5e264b2dc0c4693b60fe0a9c9cbd48aa169f7591a554d977e448f8c2b54435831f2380f3f82b0a783b92dbe2a5bf60cd2fdafc9ed7f29a59eeaacf42ac75eafeabc5fdf5a39a2daa4b3906d826c2527310ebb32ed4bd4c7e3a6d4296bf7a1695283ec5e0acd3ac8f2bcb30c6fc16baea761511099f55974d4fc57d6889e915c413068da6b8e74cf49580fd96683f8f26070b5c23ad079afcb70dab3c846f55e4f4721ca1f06f73243d08c8928aeb085782b70cc4f455d927c378b43cd98445e550255d63120144ee1b208bd4a721a448758db09aabb640b0724c4afdb471315f2bd9d515d03b45702577e70e177dad039702344cf6ae57d73398cad6576feb23f6157db11c08480dd48ecbaf0616d518e2d6b96093bbc831a60a3fed353dac13049a582f1f575d7a170461a3c00b1c2a5d4cba6ead963880b1ee088737a326ee54be3964512eae155142849b4954d15cea6b6800ed6fd81dd415004bb37580644acb980837f97e9b83502756ffbff42336d836773d1d12c561bc0ed549a8239cdfc4e027eed38e0d4224e0b8e9265df72e9dad4c76564bcb8736ef3a92ff0ec4810eb5c2a4431f046e2c76b4d6950e30ad838fe1ee866673924cf67e562a57b38a959b4466e226983f608c649050373416114dbefe5a27497ef6bca0fcf5fc40ecdf0bdf9797521341762e4de77706dee2bbf4f3bd2cb61fcd9ce4c6db4076c1351f3b67b1f1436d8aeae43ab052fb74fed2db5615b9f637d75a9c18e2aafe4ede47993e0d514a209ac77dd0b1e52d7daceba21fcdae8cbb28bcb65c0ef26079ec8e33ddf97183782969ab36aaa3642ff5191dd96160144508f7864f0b75a3fbe8b3e08edc6564061ba7604bab0e7adc4cf25744c61ea809bd689ea71b5e36b59ef8f6f2ebb5b38a09f2eed3576199b3b548ec09d0b3394b29e34aa39db69147bf10568a25fe440cd430e9628a703a9b8ba28fbd5b135169843165ce5e3f219139e128c97135f4394a48935f99d046f5cf845966ae3fd8c3350c80cbc787fe1dd0f3953ab1bb109aa31f344ce8474fe223e30e3a68aab512666c51363b1702da84e0bd3f276c5d2937bd4fb3bc4344c948c1b3c3534f2523f524f36bc310383f9714e92bb892177a4773a4c557c6e1cd523614d0e68b0ab1f4d502042ee9d23a66f0f5af3436564412f0198964339adc04e18f6bc16ce546c50702a70d738b63b2a1e684e1d60df7a53ebfa1a7c32b93deeabd5aa8f464a375f4ea57dd279994fb8fcedd7895905011ab83ad1ec3b3d1fcf86feef07d77dd83ded6e6473173ef6955bfcbd22432daf20bf1775480c6108ea20dc7f5f08d4e6fd3fa1ee268eeea006d8e5e5234634014ace090b07a1359bbdc6b0edbaebe2ab9b09f1c8eb3bd8b9aaedcf5d2196eed05a93ea8b8aa5f3c8343d2e1722d72425b3d557229aac7e578166a2bca8d565d05638d4585527687069f3f274317dbd53ab7c7e6d7ee27bb1aa8b20d2cd71343f8bc5151be504aa3f04848b65646199ffcd971fde2cf8ca2492aa438f8e99ff91a07307721a0e52b6a56ea601cd7abc658478e1834c2ec1b4b727503d5a8ebed276e607147eb4c1edfa9893cfc2315f38c86fa1c186216e5bfc9746ea2420f2600580c97d4ddc2a8dd1ec546227c5667c704c7e6e3ef4dc5118dcac6abf625812323275502b83240bb0fa74703cc962b0f600c7c5810d4446c9d5a03bb888cd0e3f2f106d16408b71fcb1d61a1d30f47647848a1adc8c3ce2bf2368699f5560c6c6461cf8ba2917d5ca14f02f99c6d2e479110c2974dfdc831cd5ff12ca563fb3fa0206e9088d00b0db95556b57b27b43d1c85513d08f3aca18251dd6a337e3030b0f07cb82ed2f7f68d76882ab08e1cc35cbdda410d590ecbd253ee4f9efc32718a520627618ba36d7aedb645254f3ea6a32f1a563597585e3fd6a57219f5896645703be2f3366f4876e2dccdb2ea97f933a4f380559014493f6b5e76cef1cb4510918f24a0b0a506c3ccc148212cc17da16265d79b6989b6216908efeb7a5a36d0ccf26c4e867508bab09914f1e330334e63108db4b21a0cf8f6fa2b277013d8f8a2f2f2f30f176c1b23b581bce187c019de260e4c7afba7b36c78034f7137f2d5535110cbf201c50f2953425a537b6848b15f3dfd962a09592a69ab7a97f1c81cb49221fe333565b587d57605c3d26880aa391f886f7540de83b16dce74e7ec8bcb9e2ffca30286145701e5d220f827dd1ab192819b45ad73d81d420c53ca8647baa5b4dcd961dacad3c3907ce901f7ad2b9777bf0d35607b6faf9f85cab9e8db7685653329bcb479381e18759778483a6a0b7d422579d347eb68a1f5e9632702f035bda8443380d7c1d6de5580ff4aeb4ad25b7d50fc951846c4a10e0dc79def2f0fcb711d772bd25de0b7e79b92c4bf1e88e2006eaec95b9c31b94483447a80cd65771aa5a4020356303f3dee6435079b7d6b411564089219f2d798ebc30503cb2fb06622089969a37880ac24c7071851a6305b4d17a0f69649961695b30b590b6292785790c6cf5827d09a16f973a2905e4637898ceae7d37a2c4eecc8a40bd19527dba02f3c11ce1c12efed32c028a6ddaf19f9c9e276528bb2b476c0df908558f51492a83086f8d205f7f2cf86ef1d3d442634ee0c07f164b7b56462dbcf6fd7e0dcd82667aaf01c4eba72ab8cb1332a41ec65ade0a21ba00cd6d89c70e56807d43189d12b3a43af8502aebb756f0a691c22ec79de8784635270fe7d3bc606c9b01419c72bfdba27fec08af34c8e5a1496784b76d039e23b534c785a9dc839801ae3e4e17c79ddc6a5f3de375a9e6ea5536d1621b98d66d0f342e7463c5b39d008b8aa721200c7df46460c58c76bb615b80d3cc875c4b5b8db59bdfd3fa4e6f7c86d5c7a3c338403636792c8174f868d100519722d27136dec5b07ccb60fe5e7295b1ba331f83563c7131907fe492855526f6460673a9b0b3a630bc0c0cf4c4491dd1a98144e24065cacbcee3e78c2d4f89e15d6498d3b381649a21d5165e0e17782789d8489ade9f049dbc0c8fd9da648b7258c4a94bae1f944c6008445c1dc9c0ff4c45a17759cbaa97281f7c025eca95df3468ad2f4fbc269c1394620cd49b29d2bede658bceff98f8cd36cb3b700c2b656cec681a0dd990cc308b780ae058d8e7d8e2a3b009fccc2b90b64a45ce9772bcefd79fdd88a7415ed968c287d41c89cbf571af898ec23e9f915606fab177905af69455e1bedb5817f7a0b09151e67c619b93d2205bedea812e194a28a850485dfb5971eca47179918763a8c583763a22ed16585913bd32967cdd9521988bef696fe629836ffa258b88fda46b0e16c59fce553d03f65ad702e27b4c52c267396ae4fa9de96a3e21980ba057a2e528267409d8b369eb8ebfdf8a2d1749334c90780101e4f963aa07202d679d967d778f3b4ae89a595d2aa7d3cd55a0b2c25210284bfacd15b7e8fcb296d6c1e25bae21063946a41e5fb195b17c77fdd93c5755867f69fd3a70bca1a3e43c7dd0b628c55227f55deafc37954a9d81cb1b0a6d6e407c2bb09373343861e64eae0249c046b07b028161449f6fc3d6dc638534916add3b6ce29ce266fc46fae75239f534f1823a44391493606b12df4cbb3a0e26806fe36051c21ccd59671dd6ee4e0ae3ffc43089d542afa2b8688a1c50261694390ebfd990812be2e797d863a3e59689e086fc3575edb51092d8889355663c013eff4135ae177850655a04675cdf7bfea8069b8821895fc6ef6d9838a5d6fe2a33ca4fb4bcf758eb362cf81d6abd43efceda5c2898f120192ad67af5b8d8b3e0acd62e8d001f4548c29240c0f7c538e3ca663e94d164d96b5e63bcec198b9af4640c892e10e52c4139aa05cbf8d904b82b926ca9fe2e6e3c9346d4a0f18fa27254b4f6c3ad057b3dbb24842ab7249f2da52a9693e7db774d13109d26f707c91d7b24636a49ca2da7b7f8debe02d12a5ccf5ee1e1b599078c758054581003f5d5470cd8b84a0284cc71fa1f05ef7dff3b5d2e9ac145b69ab3b06b51889b7d63bbea26fa98d36e79ac295bb58561a2c31327400dfcf2201e365b1e7929ce3e1fc6963f3fc758379c86c3ebd8bd5035d223e941062ed22b69d5ca1d289901ffff4f33c3c50087d8b91d249eaca7f08cd51b208407e67619055b37c3bf557cb89024aefa6488208b95d77ef763a735653632e6c0effb3d3725130e2738b9ea6772908251b7838dbf631badc1fc95615ae75fc55706fc404190a3276bc1745351b844b3352765f1c8e712a47ce55574b88743c9624bcaa875706097078f070666223ddb00b906d20d66d37d30f590586938f9fce872b7508e503cd6cb881198d41ab08ccb677c23941faceb4ba75d50d976e14d1de534f837f3396847872322549b9a0e64335659ee741a59876ec773986352688e2690a3c2a7a5e002ccdfe3523f66c1b465a964bdaed22dd173a3434fbd4556ae7cc29b379db9ce236751391963005753b8a86bb80b40bb433fe5a90796e4cec2bb0b6e86fe33efa5c773196f93ad71bc577e2b6e56cc2fd8835a30de9c5a73e6309abb9e0fd363323df33d0a00dbe053b90154fb6f4cf73302e51d261cc2fac7e044efe1149705793c8167e97dedb69abf2928c5ffde67e294476985ea8ce1a4c58270696929183b2bed260bb9c1d50ea32add1b4b1bea906135861ae1f9009efecd202cd23aeeea741d3116bd996e653c32eb548522a56137d20f3d5e9a27a962b9b75172464265e55d4aa8b8ac130f5310fe470a49544160760fcd9b0268733a78568d67a57f8e3017d76ebb225dd9e5c9d76d752d39995ee4f4348e5ab66087e87d14096233b79cc578d1cd8d41f2fff29d92b0f589cf0cb37513a4225297cbe7ee94e398e7105cec9c924ef129fb9e32de64b7dfc94103634408d74159f41e27d1d2d31b4855eacbe24bfe351464f69e476a697d45db36296862a778fb9cf86c3afd91de07d03f7ecb49decb1d3edf53e4cd49e72b2e3ed8d0329cb86ee05600e02a9afe7feb7d8c2fd4efc3d1d9eb2e795371a789602e85771eb63e7946e04a32276e3acc28ea3890dbccbe0b13b05bf502431635bc39d604d9d41507e3bcd494490f8f94622d2e6d5491e1493aa3f9723b4ccc4c651e62b4bceee2046e81759568020a314923b93082431d68cd497e824c3efc7903e04cc7ea4f5952a48f5d4d9045c219e7990435cd2c415a321e3ccc1845bc2b0458a1155f59719be9b78a1dd8918621e23d49b89852281eecfda876b357793cc5332a77063e9826777a4d42baf5049706ee7047319c2007aa3c88c177881743d94944e40e67e03ceebedbe9d6ed1f9be38186ac4a114e4f6536c892e974211994255cc054e9eec4938c462540d9953e4fa715b82022731d2a1a09d0224deff9367ee65f19584b0384ba47205dc046a56107d99f4ced6988411ba20a35be24d072d32a56fdc9c312fef69f7873ea6d166045f3c00edb6f673da8b396686cea90c534607e0daa5a97eca21d312fae2f9c5d89dea2b59162d82dd5f1e15762522da0ac1eafe527a1079ca4575bc3695f3e95994ac7059e2c7ccc2fa2118dfb1be35e993f50202576055af8952b5767f65fa101ab63abbc7d3537a43cfb9a1ee86b185cd324e43acdb5a30009b5b81ef9c2f13c6851df0fb6288d2741905396206c5bf482b640c9608828d12bf95b819ae7a2c18e3cdd1e906c1588dec64e5db2919edc17a38d688c1f3f5b5fcec708cd0cbdf1a0a85b8b9e5efa908daa9568118f62a951cad82af7d413b71d0dbffeb5027defdc3300b35c6933bcbcd92047342d301a6bdfc6459016f4b726bc83d5ea7a85dd79223ed50f4cebc221a9bfe7b7326a72f0af5c5de7392803992bb5f44774fda23cbda841e67dd75669c79e4e39272b31e0115769883c2699e34ae8a7527af93e7594bbe79f6e07af297c6803b5e82987df95c4816fc779a40ca160331dcbe4e0ac4b3bb106271e57ae96b69ad92813a6b43618e7eca6487a55ba3f01b3bdb588ebebcb68050cc1bf0e801e52d8d0965c265c05d836c3cefc048575e247e5608fa43d20c37e89ee4123981cfaf90772acc2e53cdc5fead9ea670071916715b9fd8b12245ffb37f822acf649d3bbabd9cc03a6e7ec9308eca90f5110bdb05f08843bcf2f29a9767cb813fee4fc24f90112704e5d760515bbbd36d0f2616e471b4e274d772713c714569c0e8e25e889e13716a10ee65d3ae771fc05c7b5d740552fcad755449d680ed9af2140c370661167124837594d3b3e19ebdad499e6be9e4611edaaca5e2c3f090e3c5f0ba524fa4f32cac83fb4bffa7cec1013a2912c8d53584c2ec8001a9c2d7b860f34193b8735c49f1844a8138283fb3589f48e38e745065dc3539c9968f33dff25447232d92ed2a8bde055edfdb5e59a093fc42c424d24ffacb3a4a4b3bbfa719346a8af781fe0dc149e7b4fe0440b93923627501a26dd8490174cd04ca88366aa084bbbc9ed9c27ece64e855b1ee7c1f2016cf9de827dcd08e06964949d33fefac6bdd47adbfc257f1b0c9516406c1ffcc029491beaac398bac09c7cb7a187b4d25dd2c084c81d66f74d6548c922825b3e4f9434061c6ce9b62a881e4ecc6623070cba335c1067410289d6559a83f04f399bd57ab37d5c89f099d0ce163376d11687b9685852a69f123addfd70624453ed756bfe31aea0c87be750ed5eb9256d204adcf0339e98e11d84ab63d2228d2b2193e65bc58490af651f1c2db927de3dbd6ba8e855c44f28dc2b80ebd7c3af326dfead8c09dbd68af73cd6f6a7581a9c7c027590a9414562027cb57f2ec9ee9490bf0fcb95f3193d804d5a494d547b64d0ebc1074c4d04e84b692c0f402b75d122743f371d0c3f513c1f8e6c4569d83d3391ef2075fe49c2851beb663a78b15c58f44b20133c2311289632f1c4ec001bbf15912dd91812b783447e9b50fabde2d2a337bb1068a414eb51a3e29b7a98721525c45f6d6df487860d7b23869fe226d8217a23c3ece45303a83577ea31ac4db934a61a13b71b76176c893aa5176caa71153f2a5daf58fb9146a63862efdc7562f6d87e0f5a0df55bd6bb5fb1ec7f02483119562430613bdb74ba91440049e0c21b0e25bff4a13e3ce871dfb50a0f0052b3a1968012cf9eff551861244d93fd0fb25c9915a37a3a6b80fed156eb5914355bcd793422793d63d862a7f5f146a6a8298d7049ce462732405dba2f7dce6671aede4a72fc819e072eaef31f7967ea319e1acd31cd39eb4f553719e6da284219775b5418347eef6f6c3920721ec51d56bf4104d5a7ea9674d60cff18a667d39e69bcb784bbf710b3e28edf485593624f014fef9194e50776ec492f4d4806b414143a05ca82504b8c807086aa0c15c916f0adfcf7d1ef900be73121e419a27661c9f860904aee737642f98b9a38ca9ea344f70d53aa7f9f1b0def879969341f904ada2a436d8fc4000
private def dividesCommon (q : ℕ) : Bool := commonMultiple % q == 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors1 : Band dividesCommon 1 251 := bandOf (f := dividesCommon) (a := 1) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors251 : Band dividesCommon 251 501 := bandOf (f := dividesCommon) (a := 251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors501 : Band dividesCommon 501 751 := bandOf (f := dividesCommon) (a := 501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors751 : Band dividesCommon 751 1001 := bandOf (f := dividesCommon) (a := 751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors1001 : Band dividesCommon 1001 1251 := bandOf (f := dividesCommon) (a := 1001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors1251 : Band dividesCommon 1251 1501 := bandOf (f := dividesCommon) (a := 1251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors1501 : Band dividesCommon 1501 1751 := bandOf (f := dividesCommon) (a := 1501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors1751 : Band dividesCommon 1751 2001 := bandOf (f := dividesCommon) (a := 1751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors2001 : Band dividesCommon 2001 2251 := bandOf (f := dividesCommon) (a := 2001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors2251 : Band dividesCommon 2251 2501 := bandOf (f := dividesCommon) (a := 2251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors2501 : Band dividesCommon 2501 2751 := bandOf (f := dividesCommon) (a := 2501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors2751 : Band dividesCommon 2751 3001 := bandOf (f := dividesCommon) (a := 2751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors3001 : Band dividesCommon 3001 3251 := bandOf (f := dividesCommon) (a := 3001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors3251 : Band dividesCommon 3251 3501 := bandOf (f := dividesCommon) (a := 3251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors3501 : Band dividesCommon 3501 3751 := bandOf (f := dividesCommon) (a := 3501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors3751 : Band dividesCommon 3751 4001 := bandOf (f := dividesCommon) (a := 3751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors4001 : Band dividesCommon 4001 4251 := bandOf (f := dividesCommon) (a := 4001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors4251 : Band dividesCommon 4251 4501 := bandOf (f := dividesCommon) (a := 4251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors4501 : Band dividesCommon 4501 4751 := bandOf (f := dividesCommon) (a := 4501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors4751 : Band dividesCommon 4751 5001 := bandOf (f := dividesCommon) (a := 4751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors5001 : Band dividesCommon 5001 5251 := bandOf (f := dividesCommon) (a := 5001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors5251 : Band dividesCommon 5251 5501 := bandOf (f := dividesCommon) (a := 5251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors5501 : Band dividesCommon 5501 5751 := bandOf (f := dividesCommon) (a := 5501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors5751 : Band dividesCommon 5751 6001 := bandOf (f := dividesCommon) (a := 5751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors6001 : Band dividesCommon 6001 6251 := bandOf (f := dividesCommon) (a := 6001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors6251 : Band dividesCommon 6251 6501 := bandOf (f := dividesCommon) (a := 6251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors6501 : Band dividesCommon 6501 6751 := bandOf (f := dividesCommon) (a := 6501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors6751 : Band dividesCommon 6751 7001 := bandOf (f := dividesCommon) (a := 6751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors7001 : Band dividesCommon 7001 7251 := bandOf (f := dividesCommon) (a := 7001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors7251 : Band dividesCommon 7251 7501 := bandOf (f := dividesCommon) (a := 7251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors7501 : Band dividesCommon 7501 7751 := bandOf (f := dividesCommon) (a := 7501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors7751 : Band dividesCommon 7751 8001 := bandOf (f := dividesCommon) (a := 7751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors8001 : Band dividesCommon 8001 8251 := bandOf (f := dividesCommon) (a := 8001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors8251 : Band dividesCommon 8251 8501 := bandOf (f := dividesCommon) (a := 8251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors8501 : Band dividesCommon 8501 8751 := bandOf (f := dividesCommon) (a := 8501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors8751 : Band dividesCommon 8751 9001 := bandOf (f := dividesCommon) (a := 8751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors9001 : Band dividesCommon 9001 9251 := bandOf (f := dividesCommon) (a := 9001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors9251 : Band dividesCommon 9251 9501 := bandOf (f := dividesCommon) (a := 9251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors9501 : Band dividesCommon 9501 9751 := bandOf (f := dividesCommon) (a := 9501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors9751 : Band dividesCommon 9751 10001 := bandOf (f := dividesCommon) (a := 9751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors10001 : Band dividesCommon 10001 10251 := bandOf (f := dividesCommon) (a := 10001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors10251 : Band dividesCommon 10251 10501 := bandOf (f := dividesCommon) (a := 10251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors10501 : Band dividesCommon 10501 10751 := bandOf (f := dividesCommon) (a := 10501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors10751 : Band dividesCommon 10751 11001 := bandOf (f := dividesCommon) (a := 10751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors11001 : Band dividesCommon 11001 11251 := bandOf (f := dividesCommon) (a := 11001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors11251 : Band dividesCommon 11251 11501 := bandOf (f := dividesCommon) (a := 11251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors11501 : Band dividesCommon 11501 11751 := bandOf (f := dividesCommon) (a := 11501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors11751 : Band dividesCommon 11751 12001 := bandOf (f := dividesCommon) (a := 11751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors12001 : Band dividesCommon 12001 12251 := bandOf (f := dividesCommon) (a := 12001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors12251 : Band dividesCommon 12251 12501 := bandOf (f := dividesCommon) (a := 12251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors12501 : Band dividesCommon 12501 12751 := bandOf (f := dividesCommon) (a := 12501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors12751 : Band dividesCommon 12751 13001 := bandOf (f := dividesCommon) (a := 12751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors13001 : Band dividesCommon 13001 13251 := bandOf (f := dividesCommon) (a := 13001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors13251 : Band dividesCommon 13251 13501 := bandOf (f := dividesCommon) (a := 13251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors13501 : Band dividesCommon 13501 13751 := bandOf (f := dividesCommon) (a := 13501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors13751 : Band dividesCommon 13751 14001 := bandOf (f := dividesCommon) (a := 13751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors14001 : Band dividesCommon 14001 14251 := bandOf (f := dividesCommon) (a := 14001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors14251 : Band dividesCommon 14251 14501 := bandOf (f := dividesCommon) (a := 14251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors14501 : Band dividesCommon 14501 14751 := bandOf (f := dividesCommon) (a := 14501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors14751 : Band dividesCommon 14751 15001 := bandOf (f := dividesCommon) (a := 14751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors15001 : Band dividesCommon 15001 15251 := bandOf (f := dividesCommon) (a := 15001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors15251 : Band dividesCommon 15251 15501 := bandOf (f := dividesCommon) (a := 15251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors15501 : Band dividesCommon 15501 15751 := bandOf (f := dividesCommon) (a := 15501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors15751 : Band dividesCommon 15751 16001 := bandOf (f := dividesCommon) (a := 15751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors16001 : Band dividesCommon 16001 16251 := bandOf (f := dividesCommon) (a := 16001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors16251 : Band dividesCommon 16251 16501 := bandOf (f := dividesCommon) (a := 16251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors16501 : Band dividesCommon 16501 16751 := bandOf (f := dividesCommon) (a := 16501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors16751 : Band dividesCommon 16751 17001 := bandOf (f := dividesCommon) (a := 16751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors17001 : Band dividesCommon 17001 17251 := bandOf (f := dividesCommon) (a := 17001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors17251 : Band dividesCommon 17251 17501 := bandOf (f := dividesCommon) (a := 17251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors17501 : Band dividesCommon 17501 17751 := bandOf (f := dividesCommon) (a := 17501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors17751 : Band dividesCommon 17751 18001 := bandOf (f := dividesCommon) (a := 17751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors18001 : Band dividesCommon 18001 18251 := bandOf (f := dividesCommon) (a := 18001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors18251 : Band dividesCommon 18251 18501 := bandOf (f := dividesCommon) (a := 18251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors18501 : Band dividesCommon 18501 18751 := bandOf (f := dividesCommon) (a := 18501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors18751 : Band dividesCommon 18751 19001 := bandOf (f := dividesCommon) (a := 18751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors19001 : Band dividesCommon 19001 19251 := bandOf (f := dividesCommon) (a := 19001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors19251 : Band dividesCommon 19251 19501 := bandOf (f := dividesCommon) (a := 19251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors19501 : Band dividesCommon 19501 19751 := bandOf (f := dividesCommon) (a := 19501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors19751 : Band dividesCommon 19751 20001 := bandOf (f := dividesCommon) (a := 19751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors20001 : Band dividesCommon 20001 20251 := bandOf (f := dividesCommon) (a := 20001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors20251 : Band dividesCommon 20251 20501 := bandOf (f := dividesCommon) (a := 20251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors20501 : Band dividesCommon 20501 20751 := bandOf (f := dividesCommon) (a := 20501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors20751 : Band dividesCommon 20751 21001 := bandOf (f := dividesCommon) (a := 20751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors21001 : Band dividesCommon 21001 21251 := bandOf (f := dividesCommon) (a := 21001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors21251 : Band dividesCommon 21251 21501 := bandOf (f := dividesCommon) (a := 21251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors21501 : Band dividesCommon 21501 21751 := bandOf (f := dividesCommon) (a := 21501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors21751 : Band dividesCommon 21751 22001 := bandOf (f := dividesCommon) (a := 21751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors22001 : Band dividesCommon 22001 22251 := bandOf (f := dividesCommon) (a := 22001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors22251 : Band dividesCommon 22251 22501 := bandOf (f := dividesCommon) (a := 22251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors22501 : Band dividesCommon 22501 22751 := bandOf (f := dividesCommon) (a := 22501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors22751 : Band dividesCommon 22751 23001 := bandOf (f := dividesCommon) (a := 22751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors23001 : Band dividesCommon 23001 23251 := bandOf (f := dividesCommon) (a := 23001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors23251 : Band dividesCommon 23251 23501 := bandOf (f := dividesCommon) (a := 23251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors23501 : Band dividesCommon 23501 23751 := bandOf (f := dividesCommon) (a := 23501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors23751 : Band dividesCommon 23751 24001 := bandOf (f := dividesCommon) (a := 23751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors24001 : Band dividesCommon 24001 24251 := bandOf (f := dividesCommon) (a := 24001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors24251 : Band dividesCommon 24251 24501 := bandOf (f := dividesCommon) (a := 24251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors24501 : Band dividesCommon 24501 24751 := bandOf (f := dividesCommon) (a := 24501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors24751 : Band dividesCommon 24751 25001 := bandOf (f := dividesCommon) (a := 24751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors25001 : Band dividesCommon 25001 25251 := bandOf (f := dividesCommon) (a := 25001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors25251 : Band dividesCommon 25251 25501 := bandOf (f := dividesCommon) (a := 25251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors25501 : Band dividesCommon 25501 25751 := bandOf (f := dividesCommon) (a := 25501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors25751 : Band dividesCommon 25751 26001 := bandOf (f := dividesCommon) (a := 25751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors26001 : Band dividesCommon 26001 26251 := bandOf (f := dividesCommon) (a := 26001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors26251 : Band dividesCommon 26251 26501 := bandOf (f := dividesCommon) (a := 26251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors26501 : Band dividesCommon 26501 26751 := bandOf (f := dividesCommon) (a := 26501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors26751 : Band dividesCommon 26751 27001 := bandOf (f := dividesCommon) (a := 26751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors27001 : Band dividesCommon 27001 27251 := bandOf (f := dividesCommon) (a := 27001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors27251 : Band dividesCommon 27251 27501 := bandOf (f := dividesCommon) (a := 27251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors27501 : Band dividesCommon 27501 27751 := bandOf (f := dividesCommon) (a := 27501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors27751 : Band dividesCommon 27751 28001 := bandOf (f := dividesCommon) (a := 27751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors28001 : Band dividesCommon 28001 28251 := bandOf (f := dividesCommon) (a := 28001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors28251 : Band dividesCommon 28251 28501 := bandOf (f := dividesCommon) (a := 28251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors28501 : Band dividesCommon 28501 28751 := bandOf (f := dividesCommon) (a := 28501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors28751 : Band dividesCommon 28751 29001 := bandOf (f := dividesCommon) (a := 28751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors29001 : Band dividesCommon 29001 29251 := bandOf (f := dividesCommon) (a := 29001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors29251 : Band dividesCommon 29251 29501 := bandOf (f := dividesCommon) (a := 29251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors29501 : Band dividesCommon 29501 29751 := bandOf (f := dividesCommon) (a := 29501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors29751 : Band dividesCommon 29751 30001 := bandOf (f := dividesCommon) (a := 29751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors30001 : Band dividesCommon 30001 30251 := bandOf (f := dividesCommon) (a := 30001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors30251 : Band dividesCommon 30251 30501 := bandOf (f := dividesCommon) (a := 30251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors30501 : Band dividesCommon 30501 30751 := bandOf (f := dividesCommon) (a := 30501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors30751 : Band dividesCommon 30751 31001 := bandOf (f := dividesCommon) (a := 30751) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors31001 : Band dividesCommon 31001 31251 := bandOf (f := dividesCommon) (a := 31001) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors31251 : Band dividesCommon 31251 31501 := bandOf (f := dividesCommon) (a := 31251) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors31501 : Band dividesCommon 31501 31751 := bandOf (f := dividesCommon) (a := 31501) (len := 250) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem divisors31751 : Band dividesCommon 31751 32001 := bandOf (f := dividesCommon) (a := 31751) (len := 250) (by decide +kernel)
private theorem divisorsAll : Band dividesCommon 1 32001 := (combine (combine (combine (combine (combine (combine (combine divisors1 divisors251) (combine divisors501 divisors751)) (combine (combine divisors1001 divisors1251) (combine divisors1501 divisors1751))) (combine (combine (combine divisors2001 divisors2251) (combine divisors2501 divisors2751)) (combine (combine divisors3001 divisors3251) (combine divisors3501 divisors3751)))) (combine (combine (combine (combine divisors4001 divisors4251) (combine divisors4501 divisors4751)) (combine (combine divisors5001 divisors5251) (combine divisors5501 divisors5751))) (combine (combine (combine divisors6001 divisors6251) (combine divisors6501 divisors6751)) (combine (combine divisors7001 divisors7251) (combine divisors7501 divisors7751))))) (combine (combine (combine (combine (combine divisors8001 divisors8251) (combine divisors8501 divisors8751)) (combine (combine divisors9001 divisors9251) (combine divisors9501 divisors9751))) (combine (combine (combine divisors10001 divisors10251) (combine divisors10501 divisors10751)) (combine (combine divisors11001 divisors11251) (combine divisors11501 divisors11751)))) (combine (combine (combine (combine divisors12001 divisors12251) (combine divisors12501 divisors12751)) (combine (combine divisors13001 divisors13251) (combine divisors13501 divisors13751))) (combine (combine (combine divisors14001 divisors14251) (combine divisors14501 divisors14751)) (combine (combine divisors15001 divisors15251) (combine divisors15501 divisors15751)))))) (combine (combine (combine (combine (combine (combine divisors16001 divisors16251) (combine divisors16501 divisors16751)) (combine (combine divisors17001 divisors17251) (combine divisors17501 divisors17751))) (combine (combine (combine divisors18001 divisors18251) (combine divisors18501 divisors18751)) (combine (combine divisors19001 divisors19251) (combine divisors19501 divisors19751)))) (combine (combine (combine (combine divisors20001 divisors20251) (combine divisors20501 divisors20751)) (combine (combine divisors21001 divisors21251) (combine divisors21501 divisors21751))) (combine (combine (combine divisors22001 divisors22251) (combine divisors22501 divisors22751)) (combine (combine divisors23001 divisors23251) (combine divisors23501 divisors23751))))) (combine (combine (combine (combine (combine divisors24001 divisors24251) (combine divisors24501 divisors24751)) (combine (combine divisors25001 divisors25251) (combine divisors25501 divisors25751))) (combine (combine (combine divisors26001 divisors26251) (combine divisors26501 divisors26751)) (combine (combine divisors27001 divisors27251) (combine divisors27501 divisors27751)))) (combine (combine (combine (combine divisors28001 divisors28251) (combine divisors28501 divisors28751)) (combine (combine divisors29001 divisors29251) (combine divisors29501 divisors29751))) (combine (combine (combine divisors30001 divisors30251) (combine divisors30501 divisors30751)) (combine (combine divisors31001 divisors31251) (combine divisors31501 divisors31751)))))))

private def primeTest (p : ℕ) : Bool :=
  if p ≤ 32000 then 1 < p && p.minFac == p
  else p ≤ 32000^2 && Nat.gcd p commonMultiple == 1

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.2 ▸ Nat.minFac_prime (n:=p) (by omega)
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra composite
    have sq := Nat.minFac_sq_le_self (n:=p) (by omega) composite
    have bound : p.minFac ≤ 32000 := by nlinarith [sq,h.1]
    have pos := (Nat.minFac_prime (n:=p) (by omega)).two_le
    have chk := divisorsAll p.minFac (by omega) (by omega)
    have dv : p.minFac ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp chk)
    have both := Nat.dvd_gcd (Nat.minFac_dvd p) dv
    rw [h.2] at both
    have := Nat.le_of_dvd Nat.one_pos both
    omega

private def witness (n j : ℕ) : ℕ :=
  let block := n / 32
  let packed : ℕ := (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x170a8380c1587c220b0f06024021689c32090d0401c040b8540a030b0482004118440e051e0b0481e0983c12031005828101384416090c03014040984416070c05024061087c1e0313080200e1085c12050c04014060c84c1a05190a8481e0a84c1a090b0381404118741609080280c04088341607070300c02078240e03070280802058240a03030100401000000000 else 0xd0280802118841603240b83c0a238f44a1713050240c0c84c1e09250c8501c108441e0511070301218864260d190b0480e0a84c120313070200a1a87422030f0602c0a0f844160516050240e15894421f0803808020e8441e091a0a83c18158341605240a834061084c1a07130802c0e1688c1205230d83c120f8642e071b0c034181284c1a0914080340e0a83c1603) else (if block < 3 then 0x1c0b04820108340e031a0681c0a0a82c120514048200c148942e130f060280e0c8541e09230b858040883c0a030e0582404158942e130c03818021b89c260d280e050101785416091b07014040e84c22050d06028060f8340e032209840100b8441e030c03014061a8c456192410870021e8cc4a131102808021d88c2a091709030101a8a40e051b0a84802158240e03 else 0x2a0b8481e08834160515098401a1884c1a031c0681402118842e0b30120682e1e8ac2611190c0280c218b44a07080381404238e42205180701804218ec3a070d0601c02168843e09291407010198a44e17140702c04178943e191207830121e8b41e03170b020022e95c0a031a0780c04208d456131e0e060061389442032e0d01c040e8441e093e190b436218dc6a07)) else (if block < 6 then (if block < 5 then 0x110701c0a1d8bc4e11321808418238d44a23240e04c122e9144e0f1005020021a884160914090380c1284c2207401b09c180c84c1e092f158940a379941605110700c041a8bc26070c0500c020c8541e03291184c20138742203180883c0a0f84416053012888382490c7a151c0b840161688c3a110c0400c041e8d46223180a8401a2b8c456151608808022691c7611 else 0x27108401a1087c1203160982c022c9445a092d0f05006239045605311086c2c0c84c12030b0401c040e82c12033819098061a8c42607250d83c121e8b42a07431f0d4280b8441e03240e86804218ec6a071b0b00c02289247e131a0b850021f85416091d0d82c042a8bc520b2d150941e379843e032b1105c20088240a0324090200a248f44619180983c06188842a0d) else (if block < 7 then 0x150a0440a1484c1a0b461d0b8502e96c7e15190801c021183c160917090240a2690c6e190c0481c021f8ac4e132b148a0202f88c3a031e0b854121d8a42e0d361206002258cc12071307020042f8cc5a171a090300c479c49e41160903c14198c43e031d0d050101085c2209240f0541c1288c3e05190983c0e3d9448625110701c041789c2205210b850180b84c1a05 else 0x260e03810108742e1112060200a248ec6a0d1308028060f84c1a071a0a02c021388c2a1121070200a1587c3207100481802258dc4a091c0b02002208b44e051407824101d8c42e11281286c181c8dc4a0f14088380e118541603240d868043b9649a3b371206c0c1086426091a0c834021085422091d0d8540a3595422072a0c0340e3a9749233160702c101785c0a03))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x1e0c83014248b43e032b0f8741c1187412030f0280c041d8742e0b270e0400c1087c26031407014041d8b446150f06014040f8341605220d8541a27894260f14088280a1d89c460b2407018060e85c22072512030141689c320f1d0b0340a168a42e0f2a148600c178940e051e0d830021888432151a0c85c20108742a1111060240a218dc260b1c0d84c123992c922b else 0x240a8301217894321319098300e1587c2a0f170884016228bc42171708830062f9648e312811078021284c120732148681c4aa24a24b210d8600a1187c2e07150903402218dc5a27461e8dc161388412031d0d03c0a1485c1a0b251207c021e8e4660f14070200a1084416052f12054041589432112a0b01c060c84c1a091308014020882c12031406024042a93c823d) else (if block < 11 then 0x311184c20228e45e212c120300a1b8a446191b0c84812218fc6e19290401c0438934421d1e0581804298dc3e17220e054022e9444e2516070280a28934660b1207030040f8642e0b16080300c2189c26091c0b8400a1082c12051a09038102c91c762f1006028121387c2a09260e8702216854220f1b0b81806178642205120801c0c258cc56191f080200a2889c420b else 0x240a8280c3493c4219231107c1c31974ae0b1b0602c041d87c3a0b250b028122e8f46e33170b0340e1f8ec4603210f05c181a8ac2e0b2e0c83c14278c426033114014021c89c2a0b260e83c101789446172a1387012258e45a091105008021a8a446212913838102c94c860b16078300e278f45a19320401404178b452110c0482004579649e3128128340e1589c2a13)) else (if block < 14 then (if block < 13 then 0x2709038181186426112d12864142289c1a091a08038101c8d416030f070300c1d8bc3a131c0984818248e4421f2b1105c261f89c22091e0d85c161b8a432172e12070321f8cc561f1a0b02c14288ec660b180702410359548e19180600c021689c3203381b8d40e2c9442e0f291207806188a44a132a12058201b8943e19190b838101f8d45e05330e84812279046e31 else 0x280e05c0e208bc5a212913890101884c2207150803c1a409ccc6213a190741a449ec4e112d07030121d88c0e05280e0601a1e8b456211c0801c021788422032a0f06c1e3697c92291e0c84c021287c1a03190701c0a23854220912048200a3394c3e071f0c00c021f8e44207230e058102083c160932160840c0f874260d220a81c02218c45a19190401c0a2b9446a21) else (if block < 15 then 0x16078280e288e44a1f40190380a1685c1e0b15070300c359646223240783002198c4420331158a0441d85c22031a0a04404328c45e0b3418888262e92c320334128883a1c8841e093e198a80c278d42e132b1204c06198c44e151a0803816329445e112c0a0380a1588c2e112512084201084c1a031a080280a0b83c1609150a0240a238ec3e1110060240c3093c662d else 0x1807818061a8bc260b0c05018021c8943e131709820042f97472151a0a82c101b8bc32110f0600c02188841a031707020024a9649a0314078180a1d8bc32051b0c82806218fc1a0311070080211874220542148980a15874320b1909834022e8e44e1f461b8c8341384416050f06014041e8dc52072b12890442b93c9225250a020021185c2a093b1c098281d8c44a1d)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x190b0400a1a8a42e03290a838121d89426112d0f84c202893c96091604014041c8bc46210c04018043f9dce62f160a81802228dc5627170a0200a298fc2e090e05824041d8c45219190b0480e198944215170682c041d85c22051a0881406208ec6a31180a83412248e43e15160803804258741205360f03810208d44a070d04818021686412073a190a01a1a8cc5a1d else 0x2b0a830021689c260f1c0d04414258d42e0983370e02421894220d1b0b030123696c4a07260e864101a8a4460533130200c1888c3a1737150702c3d974aa4f1c0c85002138843a091404818041d88c2607270e06c2c3a97496370803808024397482113c190c034278ec6e291f0e03c1a4b90c7e151a08014022388c3a0b300a0481e1e8a44a191c0d8400c2e8942609) else (if block < 19 then 0x2a0c05c103f9e44a233418088382e92c1e03370c82c101485c1e0314078240a1a8c452072e0b054184fa1c5a192b14070100883c1605120582006248c422052d0d834063393c962d401d8501a268bc220b321503c181b8bc3e05250e0601a248941a0735178b02c118441203240d05418208f41605220c040063096ca23d1302808024aa24d24b261087418208bc0e05 else 0x130581c022f91c5e0f180a048183990c3211180a834181084c0e031c0d04410349442e050e048200a178a44a1d240c0280c218dc661f2f1587010288cc5215481f0e43a248d45619240d858201987c260d1a0983810319642a112c150540c1888c3a13270f07024158641e032b0f8682e2c8ec4e0312060180a1b8a42e0d401d0cc423699ca203471a0c820409bc9a33)) else (if block < 22 then (if block < 21 then 0x1f0c034061f8c41a0729140501c269142a092a0f038180f85c220b582788802228c44a09250801c0452a6c761d14078381236994922b2812088181e8941e09220b01404208fc5e17290d03818208dc5e2528108642c1086426091408034165eac4a24d1e0d8600a279043213220c028062592486251c0b83804258e41203240f06c2a3b97cb6352809040122887c1a09 else 0x240a00c041887c3217331585402548f44e031f0b044142088c12051b0a03c10218d42e052e158940c3193c86030d050200a2f92c2a031e0c0500a218ac3a1318098240c1e8e466152c0e8702e178441e03380d06018118340e05210c8480219854260313070340a1d8842e093b1c8300466ad55e112511070181f8b442151108038101a8842e0f290d0300a2993c7a29) else (if block < 23 then 0x3e1a0983a679ac5e031b0401806238c4461d4c1e884203c96c4a07401908c0a1982c12052d1187418128641a072509040022290c1a07160a0401a1f8cc5a053c138481e2685c1a0b5e259142c1c87c26091c0b850041c8d41605330b83804248ac26051c0d81c0c1e8541a03170a03810268d44e211b0602c0a18864220b5e240dc4a258f45a2511070340e569747609 else 0x39188c0422b8942a031d0e058161085c22031409044164599c6e05150802802288fc0e0311080380e13844120536160740a1a8bc320d2a12040181b8642603250e068021a8cc5a210b048200c3f8d42e0742120580c1e89c3e07250e8380e1a884220f1b0b844062a8742e131b0a8480c36974a22b3a070200a3a9647e291b0d0380c0c84c22051b0c83c0e258cc4a0f))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x2c15078042a8f46e11160983c182b944963f1a08034161a88c42092a10878282d924821f3a198601a28924421f1d0a0400a208b43a0b1b0b8500a238f46a171c098400e0c84c1a031a0a03404348d442031e0e85c101a8a426073c14090361687c32131909844041685c2a1136180842e2c9348225150601802259245a212c158a410228ec72092a0f0600a1e8ec4a11 else 0x1d0501402449647e393616054220e84c0e05401e09c381b8641e0d1f0b8401a1f8d41203230f06c16278f4760d311384c201e8843e071005014021d8cc2a113619050041288c3e0b210f858061f8c44e132e1488c20208d42e032d0b8540a1484c160736188a01e218c44e250d0401c041985c2a05240d020061b8d446071506828064ba34ba3d1305014021f8e46609) else (if block < 27 then 0x1c0d8540c1087c320f140682c10379ac2e11360c03c121d8bc3e0530158941a2b90c5a1f471d0e044298ec3a112d0d02006278a42e05270a8400c218fc4215401b8bc4a5e9648e2f140903006248dc6a1f210f870264098c922d260a0340e1085c2a031a0903c104a94c8e351f0c018021b89c2607321585c1c32974ae33170902c04188642e11281289006399247a13 else 0x2f16068122f85c1a0758158a84a4896c660340140381a319348e35180a02c0c1788c321355200c02c1f8843203170b00802108741e0929118300a208ac1a0b2b1404c1a1e8c426032209814042b944460b53220f8542d91c86231b0903006188b44e0d25068200e3b994be05230f0540a2c90c622f310a8240c289147a0f281305004289042203210d05c183b9643213)) else (if block < 30 then (if block < 29 then 0x3e128440a1185422050e0602c042a93c822f2b0f06c2c2d92c6203441d0c8021f8a4220b481f0e052218ec4a131b0c0581e339449233290f820041385c1e0315088200a2a92476311c09024023793c92251f0984402198a422051b0903810359848611220e0481a2b8fc4e09291405c023797c4e1518078200a2487c22072d1286c1e3c98c7213251107028148841e03 else 0x391106c022d94462071409814041988c42031504018043393c4607120803002378dc5a0d291304c1a1489c2e15390a83016148943e13300e048181c87c32152e13034161388c22053e0d8542847a0cb21d1305018063c9445615250c8580a238ec662d320b8440a2688c3e17250e040181f894260d320c858201f8ec6a15300b8240c429e4ca351e0c05414188b41e07) else (if block < 31 then 0x1d0a02c1053a54d62f4315058203698c620f220b85804449bca23f26120741c389ac82114c1f8dc481988426033a0e05c1a2c8ec6a0b2f1208c041d8dc4607281386c243d9246e2d220b04c022c95c3a170c0401406208f42e05371407c1451a4cda571d0b0280e2891c66151407030043891c8625160a840062e914420d411e8ac281f8ec6a2127078200c2690c260b else 0x108541207652c8c82c1989c3a1130060240647a14fe2b33180902c66b0496030d02808022f94c2e09)))))
  n^3 + ((packed >>> (36*(n%32)+9*j)) % 512)

private def checked (n : ℕ) : Bool :=
  let a := witness n 0
  let b := witness n 1
  let c := witness n 2
  let d := witness n 3
  decide (n^3 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < (n+1)^3) &&
    (primeTest a && (primeTest b && (primeTest c && primeTest d)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows1 : Band checked 1 26 := bandOf (f := checked) (a := 1) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows26 : Band checked 26 51 := bandOf (f := checked) (a := 26) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows51 : Band checked 51 76 := bandOf (f := checked) (a := 51) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows76 : Band checked 76 101 := bandOf (f := checked) (a := 76) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows101 : Band checked 101 126 := bandOf (f := checked) (a := 101) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows126 : Band checked 126 151 := bandOf (f := checked) (a := 126) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows151 : Band checked 151 176 := bandOf (f := checked) (a := 151) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows176 : Band checked 176 201 := bandOf (f := checked) (a := 176) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows201 : Band checked 201 226 := bandOf (f := checked) (a := 201) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows226 : Band checked 226 251 := bandOf (f := checked) (a := 226) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows251 : Band checked 251 276 := bandOf (f := checked) (a := 251) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows276 : Band checked 276 301 := bandOf (f := checked) (a := 276) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows301 : Band checked 301 326 := bandOf (f := checked) (a := 301) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows326 : Band checked 326 351 := bandOf (f := checked) (a := 326) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows351 : Band checked 351 376 := bandOf (f := checked) (a := 351) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows376 : Band checked 376 401 := bandOf (f := checked) (a := 376) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows401 : Band checked 401 426 := bandOf (f := checked) (a := 401) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows426 : Band checked 426 451 := bandOf (f := checked) (a := 426) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows451 : Band checked 451 476 := bandOf (f := checked) (a := 451) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows476 : Band checked 476 501 := bandOf (f := checked) (a := 476) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows501 : Band checked 501 526 := bandOf (f := checked) (a := 501) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows526 : Band checked 526 551 := bandOf (f := checked) (a := 526) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows551 : Band checked 551 576 := bandOf (f := checked) (a := 551) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows576 : Band checked 576 601 := bandOf (f := checked) (a := 576) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows601 : Band checked 601 626 := bandOf (f := checked) (a := 601) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows626 : Band checked 626 651 := bandOf (f := checked) (a := 626) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows651 : Band checked 651 676 := bandOf (f := checked) (a := 651) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows676 : Band checked 676 701 := bandOf (f := checked) (a := 676) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows701 : Band checked 701 726 := bandOf (f := checked) (a := 701) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows726 : Band checked 726 751 := bandOf (f := checked) (a := 726) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows751 : Band checked 751 776 := bandOf (f := checked) (a := 751) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows776 : Band checked 776 801 := bandOf (f := checked) (a := 776) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows801 : Band checked 801 826 := bandOf (f := checked) (a := 801) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows826 : Band checked 826 851 := bandOf (f := checked) (a := 826) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows851 : Band checked 851 876 := bandOf (f := checked) (a := 851) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows876 : Band checked 876 901 := bandOf (f := checked) (a := 876) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows901 : Band checked 901 926 := bandOf (f := checked) (a := 901) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows926 : Band checked 926 951 := bandOf (f := checked) (a := 926) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows951 : Band checked 951 976 := bandOf (f := checked) (a := 951) (len := 25) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows976 : Band checked 976 1001 := bandOf (f := checked) (a := 976) (len := 25) (by decide +kernel)
private theorem rowsAll : Band checked 1 1001 := (combine (combine (combine (combine (combine (combine rows1 rows26) (combine rows51 rows76)) (combine (combine rows101 rows126) (combine rows151 rows176))) (combine (combine (combine rows201 rows226) (combine rows251 rows276)) (combine (combine rows301 rows326) (combine rows351 rows376)))) (combine (combine (combine (combine rows401 rows426) (combine rows451 rows476)) (combine (combine rows501 rows526) (combine rows551 rows576))) (combine (combine (combine rows601 rows626) (combine rows651 rows676)) (combine (combine rows701 rows726) (combine rows751 rows776))))) (combine (combine (combine rows801 rows826) (combine rows851 rows876)) (combine (combine rows901 rows926) (combine rows951 rows976))))

theorem four {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 1000) :
    4 ≤ ((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime).card := by
  have h := rowsAll n hn (by omega)
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hab,hbc,hcd,hd⟩,hpa,hpb,hpc,hpd⟩ := h
  let s : Finset ℕ := {witness n 0,witness n 1,witness n 2,witness n 3}
  have incl : s ⊆ (Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime := by
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp only [Finset.mem_filter,Finset.mem_Ioo] <;>
      exact ⟨⟨by omega,by omega⟩,primeTest_sound (by assumption)⟩
  have card : s.card = 4 := by
    simp [s,Finset.card_insert_of_notMem,show witness n 0 ≠ witness n 1 by omega,
      show witness n 0 ≠ witness n 2 by omega,show witness n 0 ≠ witness n 3 by omega,
      show witness n 1 ≠ witness n 2 by omega,show witness n 1 ≠ witness n 3 by omega,
      show witness n 2 ≠ witness n 3 by omega]
  simpa only [card] using Finset.card_le_card incl

end CubePrimeCounts.Finite
