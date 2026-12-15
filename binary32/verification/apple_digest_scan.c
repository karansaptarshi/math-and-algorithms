/* Check each complete 2^20-word block against the sponsor's independently published SHA-256. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <CommonCrypto/CommonDigest.h>
extern uint32_t eik_sigmoid(uint32_t),eik_tanh(uint32_t),eik_exp(uint32_t);
int main(int argc,char **argv){
 if(argc!=5)return 2;unsigned lo=strtoul(argv[3],0,10),hi=strtoul(argv[4],0,10);if(hi>4096||lo>=hi)return 2;
 uint32_t (*fn)(uint32_t)=!strcmp(argv[1],"sigmoid")?eik_sigmoid:!strcmp(argv[1],"tanh")?eik_tanh:eik_exp;
 unsigned char digests[4096][32];FILE *f=fopen(argv[2],"rb");if(!f||fread(digests,32,4096,f)!=4096)return 2;fclose(f);
 uint32_t *out=malloc((1U<<20)*4);unsigned bad=0;
 for(unsigned chunk=lo;chunk<hi;chunk++){
  uint32_t base=chunk<<20;for(uint32_t j=0;j<(1U<<20);j++)out[j]=fn(base+j);
  unsigned char h[32];CC_SHA256(out,4U<<20,h);
  if(memcmp(h,digests[chunk],32)!=0){printf("mismatch %u\n",chunk);fflush(stdout);bad++;}
 }
 printf("done %u %u %u\n",lo,hi,bad);free(out);return 0;
}
